"""Run the controller on the stored endpoints. Requires only PyTorch.

The observations are midpoint probabilities for A and B. We combine every
outside token into a single category because it preserves the two measured
losses for any probability mixture. This reconstructs the decision, not the
outside token identities. Use the full logits to serve actual predictions.
"""
from pathlib import Path
import gzip
import json

import torch

if __package__:
    from .controller import decide
else:
    from controller import decide


def evaluate(endpoints):
    letters = torch.tensor(endpoints, dtype=torch.float64)
    outside = 1 - letters.sum(dim=-1, keepdim=True)
    logits = torch.cat((letters, outside), -1).log()
    return decide(*logits, pair=(0, 1))


def replay(path):
    doc = json.loads(gzip.decompress(path.read_bytes()))
    assert doc['schedules'] == ['0000', '0001', '1010', '1011']
    print(doc['checkpoint'])
    print('Data         Switches     Last  Switch  Average   A/B views')
    for name, table in doc['sets'].items():
        count = total = 0
        correct = [0] * 3
        for record in table['groups']:
            # Fit first. Neither the two numbers nor the stored decision are inputs.
            out = evaluate(record['ab'])
            assert out.use_loop == record['use_loop'], (name, record['pair'], out.worst)
            count += out.use_loop
            a, b = record['pair']
            n = len(out.last)
            total += n
            s = torch.tensor([1, -1, -1, 1] * (n // 4)) * (1 if a > b else -1)
            for j, p in enumerate((out.last, out.prediction, out.clean_average)):
                assert bool((p[:, 0] != p[:, 1]).all())
                correct[j] += int(((p[:, 0] - p[:, 1]) * s > 0).sum())
        assert correct == table['correct'], (name, correct)
        print(f"{name:10s} {count:3d}/{len(table['groups']):<3d}        "
              + f'{correct[0]:3d}    {correct[1]:3d}     {correct[2]:3d}     {total:3d}')
    print('All switches and counts agree with the study.')


if __name__ == '__main__':
    torch.set_num_threads(1)
    replay(Path(__file__).with_name('views.json.gz'))
