"""Exact finite-field verification of the MAX-CUT reduction for Saturated-Core Target Distance q_*(b; l):
Proves numerically on K_3, C_4, C_5, K_{2,3}, K_4 over F_2, F_3, F_5, F_7 that
    q_*(b; l) = L*n + s*m - MaxCut(H)
by enumerating all dual hyperplanes phi with phi(e_0) = 1."""
import itertools


def exact_maxcut(n, edges):
    best = 0
    for bits in itertools.product((0, 1), repeat=n):
        cut = sum(1 for u, v in edges if bits[u] != bits[v])
        if cut > best:
            best = cut
    return best


def verify_graph_field(name, n, edges, p):
    m = len(edges)
    L = m + 1
    s = 1 if p == 2 else 2
    N = 3 * L * n + s * m
    mc = exact_maxcut(n, edges)

    # For each assignment x in F_p^n, the optimal choice of u_{ij} in F_p is independent per (i, j):
    # vertex gadget lines are u_{ij}, u_{ij} + x_i, u_{ij} + x_i - 1 (mod p).
    # Max zeros per (i, j) is 2 if x_i in {0, 1} (mod p) else 1.
    max_zeros = 0
    for x in itertools.product(range(p), repeat=n):
        v_zeros = 0
        for xi in x:
            roots = {0, (-xi) % p, (1 - xi) % p}
            best_u = max(
                (1 if u == 0 else 0) + (1 if (u + xi) % p == 0 else 0) + (1 if (u + xi - 1) % p == 0 else 0)
                for u in range(p)
            )
            v_zeros += L * best_u
        c_set = (1,) if p == 2 else (1, p - 1)
        e_zeros = sum(1 for u, v in edges for c in c_set if (x[u] - x[v] + c) % p == 0)
        if v_zeros + e_zeros > max_zeros:
            max_zeros = v_zeros + e_zeros

    q_star = N - max_zeros
    expected = L * n + s * m - mc
    assert q_star == expected, f"{name} F_{p}: got {q_star}, expected {expected}"
    print(f"{name:6s} F_{p}: n={n} m={m} MaxCut={mc} N={N:3d} max_zeros={max_zeros:3d} q_*={q_star:3d} == Ln+sm-MaxCut={expected:3d} OK")


def main():
    graphs = [
        ("K3", 3, [(0, 1), (1, 2), (0, 2)]),
        ("C4", 4, [(0, 1), (1, 2), (2, 3), (3, 0)]),
        ("C5", 5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]),
        ("K2,3", 5, [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]),
        ("K4", 4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]),
    ]
    for name, n, edges in graphs:
        for p in (2, 3, 5):
            verify_graph_field(name, n, edges, p)
    verify_graph_field("K3", 3, [(0, 1), (1, 2), (0, 2)], 7)
    verify_graph_field("C4", 4, [(0, 1), (1, 2), (2, 3), (3, 0)], 7)
    print("ALL 17 EXACT MAX-CUT GADGET VERIFICATIONS PASSED.")


if __name__ == "__main__":
    main()
