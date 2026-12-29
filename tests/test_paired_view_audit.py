"""Small controls and end-to-end checks for the research guide. No third-party imports."""

import csv
import importlib.util
import io
import json
import math
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parents[1] / "docs" / "paired_view_audit.py"
spec = importlib.util.spec_from_file_location("paired_view_audit", SCRIPT)
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)


class PairedViews(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.views = audit.read_checked(audit.STUDY / "instrument/views.json.gz", audit.VIEWS)["sets"]
        cls.plans = audit.read_checked(audit.STUDY / "results/chord_score.json", audit.PLANS)["sets"]

    def test_all_published_sets(self):
        for name, switches in dict(main=43, fit=17, reserve=29, wording=0, digits=3).items():
            with self.subTest(name=name):
                rows = audit.replay(name, self.views[name], self.plans[name])
                n, width = audit.SIZES[name]
                self.assertEqual(len({(r["x"], r["y"], r["view"]) for r in rows}), n * width)
                self.assertEqual(sum(r["use_loop"] for r in rows), switches * width)
                for before, after in (("last", "switch"), ("single", "average")):
                    both, fixed, harmed, neither = audit.compare(rows, before, after)
                    self.assertEqual(both + len(fixed) + len(harmed) + neither, len(rows))
                    net = sum((r[after] == r["truth"]) - (r[before] == r["truth"]) for r in rows)
                    self.assertEqual(len(fixed) - len(harmed), net)

    def test_lab_observations_match_replay(self):
        lab = SCRIPT.with_name("paired-view-lab.html").read_text(encoding="utf-8")
        blocks = re.findall(r'<script type="application/json" id="observations">(.*?)</script>', lab, re.S)
        self.assertEqual(len(blocks), 1)
        data = json.loads(blocks[0])
        self.assertEqual(set(data), {"main", "fit"})
        for name, groups in data.items():
            rows = audit.replay(name, self.views[name], self.plans[name])
            count, width = audit.SIZES[name]
            self.assertEqual(len(groups), count)
            for i, group in enumerate(groups):
                views = rows[i * width:(i + 1) * width]
                with self.subTest(split=name, group=i):
                    self.assertIs(group["use_loop"], views[0]["use_loop"])
                    self.assertEqual((group["x"], group["y"]), (views[0]["x"], views[0]["y"]))
                    for key in ("truth", "single", "average", "last", "switch"):
                        self.assertEqual(group[key], "".join(row[key] for row in views))

    def test_main_matches_paper_example(self):
        rows = audit.replay("main", self.views["main"], self.plans["main"])
        both, fixed, harmed, neither = audit.compare(rows, "last", "switch")
        self.assertEqual((both, len(fixed), len(harmed), neither), (434, 19, 0, 59))
        self.assertEqual(len({(r["x"], r["y"]) for r in fixed}), 16)

    def test_alignment_control_changes_only_the_input_signs(self):
        views, plans = self.views["main"], self.plans["main"]
        rows = audit.replay("main", views, plans, check_alignment=True)
        both, fixed, harmed, neither = audit.compare(rows, "average", "unaligned")
        self.assertEqual((both, len(fixed), len(harmed), neither), (280, 0, 232, 0))
        self.assertEqual(len({(r["x"], r["y"]) for r in harmed}), 29)
        # Cross-check the product comparison with a direct sum of log odds.
        raw = {tuple(g["pair"]): math.fsum(math.log(a / b) for a, b in g["ab"][0])
               for g in views["groups"]}
        for r in rows:
            margin = raw[r["x"], r["y"]]
            self.assertGreater(abs(margin), 1e-10)
            flip = r["view"] in (2, 3, 6, 7)
            self.assertEqual(r["unaligned"] == "A", (margin > 0) != flip)
        for r in rows:
            del r["unaligned"]
        self.assertEqual(rows, audit.replay("main", views, plans))

    def test_fit_counterexample_from_cli(self):
        result = subprocess.run([sys.executable, "-I", "-S", str(SCRIPT), "--split", "fit", "--rows"],
                                capture_output=True, text=True, check=True, timeout=10)
        rows = list(csv.DictReader(io.StringIO(result.stdout)))
        self.assertEqual(len(rows), 128)
        both, fixed, harmed, neither = audit.compare(rows, "single", "average")
        self.assertEqual((both, len(fixed), len(harmed), neither), (66, 58, 2, 2))
        self.assertEqual([(r["x"], r["y"], r["view"]) for r in harmed],
                         [("37", "35", "1"), ("37", "35", "4")])

    def test_group_order_does_not_matter(self):
        views, plans = self.views["fit"], self.plans["fit"]
        reversed_plans = dict(plans, groups=plans["groups"][::-1])
        self.assertEqual(audit.replay("fit", views, plans), audit.replay("fit", views, reversed_plans))

    def test_rejects_missing_replaced_or_duplicate_group(self):
        views, plans = self.views["fit"], self.plans["fit"]
        rows = views["groups"]
        for groups in ([], rows[1:], [rows[1], *rows[1:]], [dict(rows[0], pair=[1, 2]), *rows[1:]]):
            with self.assertRaises(ValueError):
                audit.replay("fit", dict(views, groups=groups), plans)
        with self.assertRaises(ValueError):
            audit.by_pair([{"pair": [1, 2]}, {"pair": [2, 1]}])

    def test_rejects_wrong_view_count_nonpositive_probability_or_flag(self):
        views = self.views["fit"]
        first, *rest = views["groups"]
        clean, *other = first["ab"]
        for group in (dict(first, ab=[clean[:-1], *other]),
                      dict(first, ab=[[[0, 1], *clean[1:]], *other]),
                      dict(first, use_loop=not first["use_loop"])):
            with self.assertRaises(ValueError):
                audit.replay("fit", dict(views, groups=[group, *rest]), self.plans["fit"])

    def test_orientation_and_ties(self):
        self.assertEqual(audit.average_choices([(3, 1), (2, 1)], [1, -1]), ["A", "B"])
        with self.assertRaises(ValueError):
            audit.average_choices([(3, 1), (3, 1)], [1, -1])
        with self.assertRaises(ValueError):
            audit.mixed_choices([(1, 2)], [(2, 1)], ["1/2"])
        with self.assertRaises(ValueError):
            audit.mixed_choices([(1, 2)], [(2, 1)], ["3/2"])

    def test_unrecognized_input_stops_before_parsing(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "views.json.gz"
            path.write_bytes(b"not the published file")
            with self.assertRaisesRegex(ValueError, "pinned input"):
                audit.read_checked(path, audit.VIEWS)


if __name__ == "__main__":
    unittest.main()
