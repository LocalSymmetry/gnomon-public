"""Adversarial stress tests for the Tight-Diagonal Closure Theorem
(Q = A - 1, d_H(p) = d_H(q), |N_C(p) cap B| >= 3, separated by t_H or delta>=3 subgraphs).

Constructs explicit nonisomorphic coupled-cycle pairs strictly OUTSIDE all SIX
prior single-leaf criteria:
  - Gap.md, Isolated.md, Arms.md, Paired.md, Closure.md, AND CONSECUTIVE_CLOSURE.md!

Tests three families:
  1. A8Q7_tri_n3..7: (A,Q)=(8,7), d_H=(5,5), biv=(3,2), t_H(p) != t_H(q) (Branch 1)
  2. A5Q4_tri_n3..7: (A,Q)=(5,4), d_H=(2,2), biv=(3,2), t_H(p) != t_H(q) (Branch 1 at min A=5!)
  3. A8Q7_k33_n3..5: (A,Q)=(8,7), d_H=(5,5), biv=(3,2), t_H(p) == t_H(q) == 0,
     separated by K_{3,3} rooted copy count (Branch 2, triangle-free locally!)
"""
from collections import Counter
from itertools import combinations
import json
import networkx as nx


def tri_count(H, u):
    nbrs = list(H[u])
    return sum(1 for a, b in combinations(nbrs, 2) if H.has_edge(a, b))


def k33_count_at(H, u):
    """Exact number of K_{3,3} subgraphs of H containing vertex u."""
    # u is on one side of K_{3,3}: pick 3 neighbors B of u, then pick 2 other common neighbors of B!
    nbrs = list(H[u])
    total = 0
    for B in combinations(nbrs, 3):
        common = set(H[B[0]]) & set(H[B[1]]) & set(H[B[2]])
        common.discard(u)
        c = len(common)
        if c >= 2:
            total += c * (c - 1) // 2
    return total


def build_A8Q7_tri(n: int):
    """(A, Q) = (8, 7), d_H(U0) = d_H(V0) = 5, biv = (3, 2), B non-independent.
    In H:
      - U_i has cycle nbrs U_{i+-1} (2) + L_i (1) + P_{i:+-1} (2) = 5 ordinary nbrs.
        P_{i:t} connects to U_i and L_{i+t} (not U_{i+-1}, not L_i), so t_H(U_0) = 0 (for n >= 4; for n=3, U0-U1-U2 is 1 triangle)!
      - V_j in K_4 (V0..V3, 3 nbrs, 3 triangles!) + E_j, E_{j-1} (2 nbrs, forming 2 more triangles V_j-V_{j+1}-E_j!) -> d_H(V0) = 5, t_H(V0) = 5!
      - Plus 2 unmarked biv arms B_{i:0}, B_{i:1} at U_i (-> biv(U0) = 3, A = 8),
        1 unmarked biv arm D_j at V_j to hub Z (-> biv(V0) = 2, Q = 7)!
    """
    C = nx.Graph()
    C.add_edges_from((f"U{i}", f"U{(i + 1) % n}") for i in range(n))
    for i in range(n):
        C.add_edge(f"U{i}", f"L{i}")
        for t in (-1, 1):
            C.add_edges_from([(f"P{i}:{t}", u) for u in (f"U{i}", f"L{(i + t) % n}", f"W{t}")])
        for j in range(2):
            C.add_edges_from([(f"B{i}:{j}", u) for u in (f"U{i}", f"L{i}")])
    # V-block: K_4 on V0..V3 + E_j -> d_H(V_j) = 5, t_H(V_j) = 5!
    C.add_edges_from(combinations([f"V{j}" for j in range(4)], 2))
    for j in range(4):
        C.add_edges_from([(f"E{j}", u) for u in (f"V{j}", f"V{(j + 1) % 4}", f"W{(-1) ** j}")])
        C.add_edges_from([(f"D{j}", u) for u in (f"V{j}", "Z")])
    # Adjacent bivalent pair (so B is NOT independent)
    C.add_edges_from([("W1", "AB1"), ("AB1", "AB2"), ("AB2", "W-1")])
    C.add_edge("y", "U0")
    C.add_edge("y", "V0")
    C.add_edge("z", "U1")
    C.add_edge("z", "V1")
    return C


def build_A5Q4_tri(n: int):
    """(A, Q) = (5, 4), d_H(U0) = d_H(V0) = 2, biv = (3, 2), B non-independent!
    In H:
      - U_i has d_H(U_i) = 2 (P_{i:+1}, P_{i:-1}, nonadjacent -> t_H(U0) = 0!), plus 2 biv arms B_{i:0}, B_{i:1} to L_i -> biv=3, A=5!
      - V_j has d_H(V_j) = 2 (E_j, E_{j-1}, wait: make E_j and E_{j-1} ADJACENT?!
        If E_0-E_1-E_2-E_3-E_0 is a 4-cycle, then V_j - E_j - E_{j-1} - V_j is a TRIANGLE -> t_H(V0) = 1 != 0 = t_H(U0)!!),
        plus 1 biv arm D_j to Z -> biv(V0) = 2, Q = 4!
    """
    C = nx.Graph()
    for i in range(n):
        C.add_edge(f"L{i}", f"L{(i + 1) % n}")
        for t in (-1, 1):
            C.add_edges_from([(f"P{i}:{t}", u) for u in (f"U{i}", f"L{(i + t) % n}", f"W{t}")])
        for j in range(2):
            C.add_edges_from([(f"B{i}:{j}", u) for u in (f"U{i}", f"L{i}")])
    for j in range(4):
        C.add_edges_from([(f"E{j}", u) for u in (f"V{j}", f"V{(j + 1) % 4}", f"W{(-1) ** j}")])
        C.add_edge(f"E{j}", f"E{(j + 1) % 4}")  # creates triangle V_j - E_j - E_{j-1} -> t_H(V_j) = 1!
        C.add_edges_from([(f"D{j}", u) for u in (f"V{j}", "Z")])
    C.add_edges_from([("W1", "AB1"), ("AB1", "AB2"), ("AB2", "W-1")])
    C.add_edge("y", "U0")
    C.add_edge("y", "V0")
    C.add_edge("z", "U1")
    C.add_edge("z", "V1")
    return C


def build_A8Q7_k33(n: int):
    """(A, Q) = (8, 7), d_H(U0) = d_H(V0) = 5, biv = (3, 2), B non-independent,
    t_H(U0) == t_H(V0) == 0 (BOTH triangle-free locally!), separated by K_{3,3} (Branch 2)!
    For n >= 4:
      - U_i: cycle U_0..U_{n-1} (2) + L_i (1) + P_{i:+-1} (2) -> d_H = 5, t_H(U0) = 0, c_{K33}(H, U0) = 0!
      - V_j: E_j, E_{j-1} (2, no V-V edges so NO triangles!) + attach V_j as one vertex of a dedicated
        triangle-free K_{3,3} gadget (3 neighbors in the K_{3,3} -> d_H(V_j) = 2 + 3 = 5, t_H(V_j) = 0, c_{K33}(H, V_j) = 1!)
        plus 1 biv arm D_j to Z -> biv(V0) = 2, Q = 7!
    """
    assert n >= 4
    C = nx.Graph()
    C.add_edges_from((f"U{i}", f"U{(i + 1) % n}") for i in range(n))
    for i in range(n):
        C.add_edge(f"U{i}", f"L{i}")
        for t in (-1, 1):
            C.add_edges_from([(f"P{i}:{t}", u) for u in (f"U{i}", f"L{(i + t) % n}", f"W{t}")])
        for j in range(2):
            C.add_edges_from([(f"B{i}:{j}", u) for u in (f"U{i}", f"L{i}")])
    for j in range(4):
        C.add_edges_from([(f"E{j}", u) for u in (f"V{j}", f"V{(j + 1) % 4}", f"W{(-1) ** j}")])
        # Dedicated K_{3,3} with left side {V_j, KA_{j:1}, KA_{j:2}} and right side {KB_{j:0}, KB_{j:1}, KB_{j:2}}
        left = [f"V{j}", f"KA{j}:1", f"KA{j}:2"]
        right = [f"KB{j}:0", f"KB{j}:1", f"KB{j}:2"]
        for a in left:
            for b in right:
                C.add_edge(a, b)
        C.add_edges_from([(f"D{j}", u) for u in (f"V{j}", "Z")])
    C.add_edges_from([("W1", "AB1"), ("AB1", "AB2"), ("AB2", "W-1")])
    C.add_edge("y", "U0")
    C.add_edge("y", "V0")
    C.add_edge("z", "U1")
    C.add_edge("z", "V1")
    return C


def sub(G, x):
    H = G.copy()
    if isinstance(x, tuple):
        H.remove_edge(*x)
    else:
        H.remove_node(x)
    return H


def reduce_twins(G):
    ids, lab = {}, {}
    for u in G:
        lab[u] = ids.setdefault(frozenset(G[u]), len(ids))
    W = nx.Graph()
    W.add_nodes_from(lab.values())
    W.add_edges_from((lab[u], lab[v]) for u, v in G.edges)
    nx.set_node_attributes(W, dict(Counter(lab.values())), "size")
    return W


def iso(G, H):
    return nx.vf2pp_is_isomorphic(reduce_twins(G), reduce_twins(H), node_label="size")


def signature(G):
    return sorted((G.degree[x], tuple(sorted(G.degree[i] for i in G[x]))) for x in G)


def check_all_criteria(C, v):
    B = {u for u in C if C.degree[u] == 2}
    H = C.subgraph([u for u in C if u not in B])
    p, q = list(C[v])
    if C.degree[p] < C.degree[q]:
        p, q = q, p
    A, Q = C.degree[p], C.degree[q]
    biv_p = sum(1 for u in C[p] if u in B)
    biv_q = sum(1 for u in C[q] if u in B)
    dH_p, dH_q = H.degree[p], H.degree[q]
    tH_p, tH_q = tri_count(H, p), tri_count(H, q)
    k33_p, k33_q = k33_count_at(H, p), k33_count_at(H, q)

    B_indep = all(C.subgraph(B).degree[u] == 0 for u in B)
    H_degs = sorted(set(dict(H.degree).values()))
    no_consec_H = all(b - a > 1 for a, b in zip(H_degs, H_degs[1:]))

    closure_ok = any(
        C.degree[i] >= 5 and C.degree[j] != C.degree[i] - 1 and sum(1 for u in C[i] if u in B) >= 3
        for i, j in [(p, q), (q, p)]
    )
    consec_closure_ok = (A >= 5 and Q == A - 1 and biv_p >= 3 and dH_p != dH_q and dH_p != dH_q + 1)
    gap_ok = B_indep and no_consec_H
    isolated_ok = B_indep and (dH_q == 0)
    arms_ok = any(
        C.degree[i] >= 2 * H.degree[i] + 3 and C.degree[i] - 1 != C.degree[j] and (C.degree[i] > 3 or B_indep)
        for i, j in [(p, q), (q, p)]
    )
    sigma = sum(
        (C.degree[i] - 1 - (1 + H.degree[i])) / (1 + H.degree[i])
        for i, j in [(p, q), (q, p)]
        if C.degree[i] >= 5 and C.degree[i] - 1 != C.degree[j] and C.degree[i] - 1 - (1 + H.degree[i]) > 0
    )
    paired_ok = sigma >= 1.0 - 1e-12
    tight_diag_ok = (
        A >= 5 and Q == A - 1 and biv_p >= 3 and dH_p == dH_q and (tH_p != tH_q or k33_p != k33_q)
    )
    return {
        "A": A, "Q": Q, "dH_p": dH_p, "dH_q": dH_q, "biv_p": biv_p, "biv_q": biv_q,
        "tH_p": tH_p, "tH_q": tH_q, "k33_p": k33_p, "k33_q": k33_q,
        "prior_any": closure_ok or consec_closure_ok or gap_ok or isolated_ok or arms_ok or paired_ok,
        "tight_diag_ok": tight_diag_ok,
    }


def verify_pair(C, label):
    assert nx.is_connected(C) and min(dict(C.degree).values()) >= 2
    assert C.degree["y"] == 2 and C.degree["z"] == 2
    assert iso(sub(C, "y"), sub(C, "z")), f"{label}: C-y !~= C-z"
    info_y = check_all_criteria(C, "y")
    info_z = check_all_criteria(C, "z")
    assert info_y == info_z, f"{label}: mismatch {info_y} vs {info_z}"
    assert not info_y["prior_any"], f"{label}: covered by a prior criterion! {info_y}"
    assert info_y["tight_diag_ok"], f"{label}: tight_diag_ok failed! {info_y}"

    G, H = C.copy(), C.copy()
    G.add_edge("x", "y")
    H.add_edge("x", "z")
    assert signature(G) == signature(H) and not iso(G, H), f"{label}: sig or iso failed"

    piles = {}
    for f in H.edges:
        hc = sub(H, f)
        piles.setdefault(tuple(signature(hc)), []).append(hc)
    e0 = ("U0", "B0:0")
    sep = None
    for e in [e0] + [ed for ed in G.edges if ed != e0 and ed != (e0[1], e0[0])]:
        gc = sub(G, e)
        if not any(iso(gc, hc) for hc in piles.get(tuple(signature(gc)), [])):
            sep = e
            break
    assert sep is not None, f"{label}: no separating card!"
    print(
        f"{label:18s} |V|={len(G):3d} |E|={G.number_of_edges():3d} "
        f"(A,Q)=({info_y['A']},{info_y['Q']}) dH=({info_y['dH_p']},{info_y['dH_q']}) "
        f"biv=({info_y['biv_p']},{info_y['biv_q']}) tH=({info_y['tH_p']},{info_y['tH_q']}) "
        f"k33=({info_y['k33_p']},{info_y['k33_q']}) sep={sep}",
        flush=True,
    )
    return {"label": label, "V": len(G), "E": G.number_of_edges(), **info_y, "sep": list(sep)}


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    out = []
    for n in range(3, 8):
        out.append(verify_pair(build_A8Q7_tri(n), f"A8Q7_tri_n{n}"))
    for n in range(3, 8):
        out.append(verify_pair(build_A5Q4_tri(n), f"A5Q4_tri_n{n}"))
    for n in range(4, 7):
        out.append(verify_pair(build_A8Q7_k33(n), f"A8Q7_k33_n{n}"))
    print(f"ALL VERIFIED TIGHT-DIAGONAL PAIRS: {len(out)} / {len(out)}")
    with open("stress_tight_diagonal_results.json", "w", encoding="utf-8") as f:
        json.dump({"verified_count": len(out), "pairs": out}, f, indent=2)


if __name__ == "__main__":
    main()
