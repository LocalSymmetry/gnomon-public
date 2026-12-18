"""Finite checks of the upper-bound example and arithmetic in TwoSigns.md.

Only the Python standard library is required. These are consistency checks,
not a search through all codewords or a formal proof of the lower bound.
"""

from itertools import product


def check_graph(p, extension, polynomial):
    # The monic irreducible polynomial is x^extension + sum polynomial[i]*x^i.
    q = p**extension
    assert extension == len(polynomial)
    elements = list(product(range(p), repeat=extension))
    zero = elements[0]
    one = (1,) + zero[1:]

    def sub(x, y):
        return tuple((a-b) % p for a, b in zip(x, y))

    def mul(x, y):
        c = [0] * (2*extension-1)
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                c[i+j] += a*b
        for m in range(len(c)-1, extension-1, -1):
            for j, b in enumerate(polynomial):
                c[m-extension+j] -= b*c[m]
        return tuple(a % p for a in c[:extension])

    def power(x, k):
        a = one
        for _ in range(k):
            a = mul(a, x)
        return a

    # Check the ring really is a field.
    assert all(len({mul(x, y) for y in elements}) == q
               for x in elements if x != zero)
    determined = {power(x, p-1) for x in elements if x != zero}
    h = (q-p)//(p-1)
    assert len(determined) == h+1 and one in determined
    graph = {x: power(x, p) for x in elements}
    empty = 0
    # All q^2 nonvertical lines, including their point at infinity.
    for m in elements:
        sizes = dict.fromkeys(elements, 0)
        for x, y in graph.items():
            sizes[sub(y, mul(m, x))] += 1
        for size in sizes.values():
            negative = int(m not in determined)
            assert (size-negative) % p == 0
            assert size == 1 if negative else size in (0, p)
            if m == one and size == 0:
                empty += 1
    # The vertical direction is always a negative mark.
    assert len(graph) == q and all(x in graph for x in elements)
    negatives = q+1-len(determined)
    assert negatives % p == 0 and len(graph)+negatives == 2*q-h
    assert empty == q-q//p
    print(f"q={q}, weight={2*q-h}, lines={q*q+q+1}, "
          f"empty lines of slope one={empty}")


def check_parameters():
    cases = 0
    for p in (3, 5, 7, 11, 13, 17, 19, 23):
        for exponent in range(2, 17):
            q = p**exponent
            h = (q-p)//(p-1)
            d = 2*q-h
            assert p*d-2*(p-1)*q-2*p == (p-2)*h < q
            assert (2*p+1)*d-4*p*q-12 == 2*p-3*h-12 < 0
            assert (p-1)*d == (2*p-3)*q+p
            assert (p+1)*h-2*p < 2*q
            for delta in (0, p*(h//(2*p))):
                a, b = q-delta, q-h+delta
                D = a+(p-1)*b-(p-1)*q-p
                assert 2*D < b and D == (p-2)*delta
                assert a+b == d and a >= b
            for t in range(2, exponent//2+1):
                rho = p**t
                j = (p+(p-2)*rho)//(p-1)
                assert rho//p+1 < j < rho < 2*j
            cases += 1
    print(f"Parameter checks passed for {cases} prime powers.")


if __name__ == "__main__":
    for prime in (3, 5, 7, 11):
        check_graph(prime, 1, (0,))
        nonsquare = next(x for x in range(2, prime) if pow(x, (prime-1)//2, prime) != 1)
        check_graph(prime, 2, (-nonsquare, 0))
    check_graph(3, 3, (1, -1, 0))
    check_graph(5, 3, (1, 1, 0))
    check_parameters()

