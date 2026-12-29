"""Replay paired A/B decisions from Gnomon's saved measurements with Python 3.10+.

Run from the repository root with python3 -I docs/paired_view_audit.py
See consumer-compute-guide.md for the question, prediction and interpretation.
No model, network, third-party modules or writes. The two input files come from
results/loop-composition at 530d33b743366d6c5b55cedd48b8ab77a4e78933.
"""

import argparse
import csv
import gzip
import hashlib
import json
import sys
from fractions import Fraction
from math import prod
from pathlib import Path

STUDY = Path(__file__).resolve().parents[1] / "results" / "loop-composition"
VIEWS = "8952dd189052dba09f17062e913d560de62c1a4c872ba7455d7f71b1933a50f5"
PLANS = "e2d7a642978e4d3eacc6655f15b8afcd73bfbdea863ce55ff86fd17323489dba"
# Number of groups, then views per group. See the study's main comparison table.
SIZES = {"main": (64, 8), "fit": (32, 4), "reserve": (32, 8),
         "wording": (16, 8), "digits": (16, 8)}


def read_checked(path, digest):
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != digest:
        raise ValueError(f"{path.name} differs from the pinned input. Check the revision.")
    if path.suffix == ".gz":
        raw = gzip.decompress(raw)
    # Use exact ratios for the *recorded decimals*, without adding float rounding.
    return json.loads(raw, parse_float=Fraction)


def by_pair(groups):
    result = {}
    for group in groups:
        x, y = group["pair"]
        if x == y or (x, y) in result or (y, x) in result:
            raise ValueError(f"Invalid or repeated pair {(x, y)}")
        result[x, y] = group
    return result


def winner(a, b):
    if a == b:
        raise ValueError("Tied A/B scores. Stop and review the scoring rule.")
    return "A" if a > b else "B"


def average_choices(clean, signs, *, align_inputs=True):
    # Each minus sign exchanges A and B. The product test has the same sign
    # as the mean log odds, since all probabilities are positive. The control
    # changes only the input signs. Both rules decode with the same output signs.
    aligned = [(b, a) if align_inputs and s == -1 else (a, b)
               for (a, b), s in zip(clean, signs, strict=True)]
    first = prod(a for a, b in aligned)
    second = prod(b for a, b in aligned)
    return [winner(first, second) if s == 1 else winner(second, first) for s in signs]


def mixed_choices(off, on, weights):
    # Reuse the study's fitted weights. Reconstruct choices, not the optimization.
    choices = []
    for (a, b), (c, d), weight in zip(off, on, weights, strict=True):
        w = Fraction(weight)
        if not 0 <= w <= 1:
            raise ValueError("Mixture weight outside [0, 1]")
        choices.append(winner((1 - w) * a + w * c, (1 - w) * b + w * d))
    return choices


def replay(split, measurements, plans, *, check_alignment=False):
    count, width = SIZES[split]
    inputs = by_pair(measurements["groups"])
    fitted = by_pair(plans["groups"])
    if inputs.keys() != fitted.keys() or len(inputs) != count:
        raise ValueError("Unexpected or unmatched group IDs")
    # Original, swap options, reverse the question, both. Repeat for B printed first.
    signs = (1, -1, -1, 1) * (width // 4)
    rows = []
    for (x, y), group in inputs.items():
        plan = fitted[x, y]
        if group["use_loop"] is not plan["relative"]:
            raise ValueError(f"Switch flags disagree for {(x, y)}")
        clean, final, early, both = group["ab"]
        for block in (clean, final, early, both):
            if len(block) != width or any(min(a, b) <= 0 or a + b > 1 for a, b in block):
                raise ValueError(f"Invalid view count or probabilities for {(x, y)}")
        single = [winner(a, b) for a, b in clean]
        average = average_choices(clean, signs)
        if check_alignment:
            unaligned = average_choices(clean, signs, align_inputs=False)
        last = mixed_choices(clean, final, plan["plans"]["last"]["weights"])
        switch = last
        if group["use_loop"]:
            switch = mixed_choices(early, both, plan["loop_vs_last"]["weights"])

        # Only now use the numerical answer to mark each of the four predictions.
        for i, s in enumerate(signs):
            truth = "A" if (x - y) * s > 0 else "B"
            rows.append(dict(split=split, x=x, y=y, view=i + 1, truth=truth,
                             single=single[i], average=average[i], last=last[i],
                             switch=switch[i], use_loop=group["use_loop"]))
            if check_alignment:
                rows[-1]["unaligned"] = unaligned[i]

    # Published totals are a cross-check, never the source of our choices.
    for name, field in (("single", "clean"), ("average", "average"),
                        ("last", "last"), ("switch", "relative")):
        score = sum(row[name] == row["truth"] for row in rows)
        if score != plans["summary"][field]["correct"]:
            raise ValueError(f"{split}/{name} disagrees with the published total")
    return rows


def compare(rows, before, after):
    fixed, harmed = [], []
    both = neither = 0
    for row in rows:
        a = row[before] == row["truth"]
        b = row[after] == row["truth"]
        if a and b:
            both += 1
        elif b:
            fixed.append(row)
        elif a:
            harmed.append(row)
        else:
            neither += 1
    return both, fixed, harmed, neither


def report(rows):
    groups = {(r["x"], r["y"]) for r in rows}
    print(f'{rows[0]["split"]}: {len(groups)} groups, {len(rows)} views')
    comparisons = [("last", "switch"), ("single", "average")]
    if "unaligned" in rows[0]:
        comparisons.append(("average", "unaligned"))
    for before, after in comparisons:
        both, fixed, harmed, neither = compare(rows, before, after)
        changed = {(r["x"], r["y"]) for r in fixed + harmed}
        print(f"{before} -> {after}: {both + len(harmed)} -> {both + len(fixed)}"
              f", {len(fixed)} fixes, {len(harmed)} regressions, {len(changed)} groups changed")
        print(f"  Both correct: {both}. Both wrong: {neither}.")
        for r in harmed[:5]:
            print(f'  Regression: {r["x"]} vs {r["y"]}, view {r["view"]}')
        if len(harmed) > 5:
            print("  First 5 regressions shown. Use --rows for all paired choices.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--split", default="main", choices=SIZES)
    parser.add_argument("--rows", action="store_true", help="print paired CSV instead of a summary")
    parser.add_argument("--check-alignment", action="store_true",
                        help="also average without aligning the inputs, keeping output signs fixed")
    args = parser.parse_args()
    try:
        observations = read_checked(STUDY / "instrument/views.json.gz", VIEWS)
        plans = read_checked(STUDY / "results/chord_score.json", PLANS)
        if observations["source"] != PLANS or observations["schedules"] != ["0000", "0001", "1010", "1011"]:
            raise ValueError("Unexpected source or schedule order")
        rows = replay(args.split, observations["sets"][args.split], plans["sets"][args.split],
                      check_alignment=args.check_alignment)
    except (OSError, ValueError, KeyError) as error:
        parser.exit(1, f"Audit stopped: {error}\n")
    if args.rows:
        writer = csv.DictWriter(sys.stdout, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    else:
        report(rows)


if __name__ == "__main__":
    main()
