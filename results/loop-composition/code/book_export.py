"""Build the book's small numerical record from the public scalar tables."""
from argparse import ArgumentParser
from math import cosh, exp, log
from pathlib import Path
from enclose import ROOT, D, Q, iv, read, sha
from scalars import fetch, unpack_fixed


def curve():
    source = fetch(ROOT / 'data/order_inputs.json.gz')['sets']['far1']
    full = fetch(ROOT / 'data/order_baselines.json.gz')['sets']['far1']
    assert source['pairs'][10] == [41, 48]
    n = 10 * 8 + 7
    v, p = unpack_fixed(source['entries']['202'])[n]
    knots = []
    for s in (Q(i, 16) for i in range(17)):
        m = p.val(v * iv(s)).mid()
        F = sum(full['202']['values'][str(s)][n]) / (2 * D)
        knots.append([float(s), 1 / (1 + exp(-m)), 2 * cosh(m / 2) * exp(-F)])
    return dict(question="Which number is smaller? B: 41 A: 48\nAnswer:",
                writes=[1, 0, 1], columns=["strength", "share_A", "mass_AB"], knots=knots)


def runs():
    histories = fetch(ROOT / 'data/histories.json.gz')
    mass = fetch(ROOT / 'data/mass.json.gz')['history']
    pairs = read(ROOT / 'data/experiment.json')['groups']['support']
    rows = []
    for prefix, gain in [('000', 0), ('100', 0), ('101', 0), ('101', Q(1, 2))]:
        key = '_'.join(str(128 * int(i)) for i in prefix)
        inputs = unpack_fixed(histories[key]['scalar']['entries'])
        margins = [p.val(a * iv(gain)).mid() for a, p in inputs]
        F = [sum(v) / (2 * D) for v in mass[prefix]['values'][str(gain)]]
        assert len(margins) == len(F) == 4 * len(pairs) == 128
        rows.append(dict(gates=[*map(int, prefix), float(gain)], margin=margins, full_common=F))
    return dict(pairs=pairs, align=[1, -1, -1, 1], runs=rows)


def outcomes():
    views = fetch(ROOT / 'instrument/views.json.gz')
    assert views['source'] == sha(ROOT / 'results/chord_score.json')
    scores = read(ROOT / 'results/chord_score.json')['sets']
    result = {}
    for name, rows in views['sets'].items():
        groups = []
        for data, plan in zip(rows['groups'], scores[name]['groups'], strict=True):
            assert data['pair'] == plan['pair']
            cost = plan['loop_vs_last']['minimum']
            assert (cost['upper'] < 0) == plan['relative'] == data['use_loop']
            assert cost['upper'] < 0 or cost['lower'] > 0
            # A stored mixture is one probability mixture per presentation.
            def margins(offset, candidate):
                weights = list(map(Q, candidate['weights']))
                def margin(pair, other, weight):
                    a, b = [(1 - float(weight)) * u + float(weight) * v
                            for u, v in zip(pair, other, strict=True)]
                    return log(a / b)
                return [margin(u, v, w) for u, v, w in
                        zip(data['ab'][offset], data['ab'][offset + 1], weights, strict=True)]
            g = dict(pair=data['pair'], worst=[cost[k] / cost['scale'] for k in ('lower', 'upper')])
            if name == 'main':
                g.update(clean=[log(a / b) for a, b in data['ab'][0]],
                         last=margins(0, plan['plans']['last']),
                         loop=margins(2, plan['plans']['loop']),
                         refit=margins(2, plan['loop_vs_last']))
            groups.append(g)
        result[name] = groups
    return result


def export():
    archive = read(ROOT / 'results/instrument.json')
    live = archive['live']
    tokens = ['Which', ' number', ' is', ' larger', '?', ' A', ':', ' ', '1', '6',
              ' B', ':', ' ', '2', '5', '\n', 'Answer', ':']
    assert ''.join(tokens) == live['question']
    return dict(checkpoint=fetch(ROOT / 'instrument/views.json.gz')['checkpoint'],
                source='https://github.com/LocalSymmetry/gnomon-public/tree/main/results/loop-composition',
                view_order=['original', 'swap', 'reverse', 'both'],
                repeated='For eight views, repeat the same four transformations with B printed first.',
                signed=dict(tokens=tokens, scores=['margin', 'outside', 'log_mass'],
                            gates=[0.5] * 4, **live),
                reset=archive['resets'], composition=runs(), chord=curve(), decisions=outcomes())


if __name__ == '__main__':
    import json
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('--output', required=True, type=Path)
    dest = cli.parse_args().output
    dest.write_text(json.dumps(export(), ensure_ascii=False, indent=None, separators=(',', ':'),
                               allow_nan=False) + '\n', encoding='utf-8')
