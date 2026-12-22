"""Which aligned choices can change while protecting every possible key?

Use the same integer enclosures as the endpoint calculation. No answer labels
are used to compute the bound. Only the last field compares with arithmetic.
"""
from enclose import D, LOG_TWO, ROOT, iv, loss, mean, sign, read
from scalars import fetch, unpack_fixed


def tables():
    data = fetch(ROOT / "data/order_inputs.json.gz")["sets"]
    hist = fetch(ROOT / "data/histories.json.gz")
    pairs = read(ROOT / "data/experiment.json")["groups"]["support"]
    yield "fit", pairs, 4, unpack_fixed(hist["0_0_0"]["scalar"]["entries"])
    for name, ids in [("reserve", ["0", "1"]), ("main", ["near0", "near1", "far0", "far1"]),
                      ("wording", ["wording0"]), ("digits", ["digits0"])]:
        rows = [data[key] for key in ids]
        yield (name, [p for row in rows for p in row["pairs"]], 8,
               [v for row in rows for v in unpack_fixed(row["entries"]["000"])])


def analyze():
    counts = {}
    expected = read(ROOT / "results/chord_score.json")["sets"]
    for name, pairs, size, entries in tables():
        assert pairs == [g["pair"] for g in expected[name]["groups"]]
        assert size * len(pairs) == len(entries)
        margins = [sign(i) * p.val(iv(0)) for i, (_, p) in enumerate(entries)]
        gaps = []
        free = []
        incorrect = []
        for j, pair in enumerate(pairs):
            block = margins[j*size:(j+1)*size]
            winner = mean(block).sign()
            assert winner
            # log(2 g_winner) = log 2 - mean pair loss on the pooled winner.
            gap = LOG_TWO - mean([loss(winner * x) for x in block])
            assert gap.sign(), (name, j)
            gaps.append(gap)
            if gap.h < 0:
                free.append(j + 1)
            if (pair[0] > pair[1]) != (winner > 0):
                incorrect.append(j + 1)
        lower = min(g.l for g in gaps) / D
        counts[name] = (len(free), len(set(incorrect) & set(free)), len(pairs))
        print(name, counts[name], "min log(2 g_winner) lower", lower, "unlocked rows", free)
        if name == "main":
            assert min(g.l for g in gaps) > iv(0).h
    assert counts == dict(fit=(7, 1, 32), reserve=(0, 0, 32), main=(0, 0, 64),
                          wording=(0, 0, 16), digits=(0, 0, 16))
    print("Counts are changeable, changeable and currently wrong, total groups.")


if __name__ == "__main__":
    analyze()
