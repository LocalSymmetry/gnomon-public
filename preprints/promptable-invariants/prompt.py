"""A bounded ReLU prompt over unlabeled partition shapes, after decoding."""
from collections import Counter
from triple_code import decode


def profiles(n, cap=None):
    if n == 0:
        yield ()
        return
    for i in range(n if cap is None else min(n,cap), 0, -1):
        for rest in profiles(n-i, i):
            yield (i,) + rest


def domain(n):
    # Identify the one-block partition with the all-singleton partition.
    return tuple(a for a in profiles(n) if a != (n,))


def relu(x):
    return max(0, x)


def select(labels, instructions, bound=1):
    n = len(labels)
    shapes = domain(n)
    if len(instructions) != len(shapes) or any(abs(v)>bound for v in instructions):
        raise ValueError('invalid prompt length or magnitude')
    degrees = [sum(t == s for s in labels) for t in labels]
    # n times the average per-item signal at size t equals t times
    # the number of size-t blocks. Weighted counts still separate shapes.
    feature = tuple(sum(relu(d-t+1)-2*relu(d-t)+relu(d-t-1)
                        for d in degrees) for t in range(1,n+1))
    total = 0
    for shape, value in zip(shapes, instructions):
        target = tuple(t*shape.count(t) for t in range(1,n+1))
        match = relu(1-sum(relu(x-y) for x,y in zip(feature,target)))
        total += relu(value+bound*match-bound)-relu(-value+bound*match-bound)
    return total


def answer(n, observation, instructions):
    labels = decode(n, observation)
    if labels is None:
        raise ValueError('input outside the guaranteed decoding region')
    return select(labels, instructions)


if __name__ == '__main__':
    from check import partitions, oracle
    if not __debug__:
        raise RuntimeError('Run without -O to keep assertions enabled.')
    for n in (5,6,7):
        shapes = domain(n)
        tests = 0
        for p in partitions(n):
            z = tuple(sorted(Counter(p).values(), reverse=True))
            expected = (1,)*n if z == (n,) else z
            received = list(oracle(p))
            if n >= 6:
                received[0] ^= 1
            received[-1] = None
            recovered = decode(n, received)
            assert recovered is not None
            for i, candidate in enumerate(shapes):
                inst = tuple(1 if j == i else -1 for j in range(len(shapes)))
                assert select(recovered,inst) == (1 if candidate == expected else -1)
                tests += 1
        print(f'n={n}  prompt dimension={len(shapes)}  signed selector tests={tests}')
