"""Exact decoding of partition triple tables. Python 3.10+, standard library.

Coordinates are in itertools.combinations(range(n), 3) order.
None denotes an erasure. A binary zero word represents both extreme partitions.
"""
from itertools import combinations, product


def encode(labels):
    return tuple(int(len(set(t)) == 2) for t in combinations(labels, 3))


def components(vertices, adjacent):
    unseen = set(vertices)
    while unseen:
        todo = [unseen.pop()]
        group = set(todo)
        while todo:
            x = todo.pop()
            new = {y for y in unseen if adjacent(x, y)}
            unseen.difference_update(new)
            todo.extend(new)
            group.update(new)
        yield group


def link_candidates(v, vertices, link):
    """Every possible set of blockmates is empty or a complement component."""
    options = [set(), *components(vertices, lambda i, j: not link[i][j])]
    for mates in options:
        groups = [{v} | mates]
        groups.extend(components(vertices - mates, lambda i, j: link[i][j]))
        labels = [0] * (len(vertices) + 1)
        for group in groups:
            for i in group:
                labels[i] = min(group)
        yield tuple(labels)


def decode(n, data):
    """Return a canonical block-minimum labeling, or None outside the radius.

    For a decoded zero word choose the discrete partition by convention.
    The known distance is 2 at n=5 and n-2 thereafter.
    """
    if n < 5:
        raise ValueError("need at least five items")
    data = tuple(data)
    triples = list(combinations(range(n), 3))
    if len(data) != len(triples) or any(x not in (None, 0, 1) for x in data):
        raise ValueError("supply a ternary observation for each triple")
    d = 2 if n == 5 else n-2
    erased = data.count(None)
    if erased >= d:
        return None
    for v in range(n):
        vertices = set(range(n)) - {v}
        link = [[0]*n for _ in range(n)]
        holes, known = [], []
        for t, z in zip(triples, data):
            if v not in t:
                continue
            i, j = (a for a in t if a != v)
            if z is None:
                holes.append((i,j))
            else:
                link[i][j] = link[j][i] = z
                known.append((i,j))
        if len(holes) > 2:
            continue
        # A true anchor exists at weighted incident error at most two.
        for completion in product((0,1), repeat=len(holes)):
            for (i,j), bit in zip(holes,completion):
                link[i][j] = link[j][i] = bit
            flips = [None] if holes else [None, *known]
            for flip in flips:
                if flip is not None:
                    i,j = flip
                    link[i][j] ^= 1
                    link[j][i] ^= 1
                for labels in link_candidates(v, vertices, link):
                    word = encode(labels)
                    errors = sum(a != b for a,b in zip(data,word) if a is not None)
                    if 2*errors + erased < d:
                        return labels if any(word) else tuple(range(n))
                if flip is not None:
                    link[i][j] ^= 1
                    link[j][i] ^= 1
    return None
