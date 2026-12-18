"""Adversarial stress tests for the Consecutive-Degree Closure Theorem (Q = A - 1).

Tests an explicit coupled-cycle family of nonisomorphic single-leaf rivals
(G = C + xy, H = C + xz) with:
  - identical unmarked core C (connected, min degree >= 2),
  - isomorphic root-deleted cores C - y ~= C - z,
  - identical parent degree and neighbor-degree signatures,
  - consecutive mark-neighbor core degrees (A, Q) = (A, A - 1) with A >= 5,
  - |N_C(p) cap B| >= 3,
  - strictly OUTSIDE Closure.md, Gap.md, Isolated.md, Arms.md, and Paired.md
    on BOTH endpoints p and q!

Verifies for every instance:
  1. All hypotheses of the Consecutive-Degree Closure Theorem hold.
  2. All five prior Dec 16 single-leaf criteria fail on both endpoints.
  3. The deck-extracted invariants (d_H(p), d_H(q)) and L-degree histogram match
     directly computed values on both G and H.
  4. G and H are nonisomorphic, while C - y ~= C - z and signature(G) == signature(H).
  5. Every instance has an explicit card in the ordinary edge deck of G that is
     absent from the entire ordinary edge deck of H.
"""
from collections import Counter
from itertools import combinations
import json
import networkx as nx


def build_consecutive_core(n: int, a_biv: int, q_ord_extra: int,
                           p_ord_extra: int = 0, add_adj_biv: bool = True):
    """Build a connected core C with non-conjugate bivalent marks y, z
    sharing root-deleted core C - y ~= C - z, with consecutive neighbor degrees
    (A, Q) = (d_C(p), d_C(q)), Q = A - 1, |N_C(p) cap B| >= 3, and
    |N_C(q) cap B| = 1 (so q has ONLY the mark as a bivalent neighbor!).

    Base symmetry:
      - U_0..U_{n-1}: cycle of length n, with coupled gadgets to L_0..L_{n-1}
        and W_{-1}, W_{+1}, plus a_biv parallel bivalent arms B_{i:j} between
        U_i and L_i (and optional extra ordinary clique/star attachments on U_i).
      - V_0..V_3: ordinary block with cyclic symmetry (4-cycle + diagonals +
        coupled E_j gadgets to W_{+1}, W_{-1}) plus q_ord_extra ordinary
        attachments per V_j so d_C(V_j) = Q = A - 1 and |N_C(V_j) cap B| = 1.
      - Optional adjacent bivalent pair (so B is NOT independent, breaking
        Gap.md and Isolated.md even further!).
      - Two bivalent candidate marks: y joined to (U_0, V_0), z joined to (U_1, V_1).
        Because U_0->U_1 shifts parity on W_{+1}, W_{-1} differently from V_0->V_1,
        (U_0, V_0) and (U_1, V_1) are NOT conjugate in Aut(C) while C - y ~= C - z!
    """
    C = nx.Graph()
    # U-ring (n >= 3)
    C.add_edges_from((f"U{i}", f"U{(i + 1) % n}") for i in range(n))
    for i in range(n):
        C.add_edge(f"U{i}", f"L{i}")
        for t in (-1, 1):
            # P_{i:t} has degree 3 (ordinary), linking U_i, L_{(i+t)%n}, W_t
            C.add_edges_from([(f"P{i}:{t}", u) for u in (f"U{i}", f"L{(i + t) % n}", f"W{t}")])
        for j in range(a_biv):
            # Bivalent arm between U_i and L_i
            C.add_edges_from([(f"B{i}:{j}", u) for u in (f"U{i}", f"L{i}")])
        for k in range(p_ord_extra):
            # Extra ordinary triangle attached to U_i (adds 1 to d_H(U_i), 0 to bivs)
            a, b, c = f"PU{i}:{k}:a", f"PU{i}:{k}:b", f"PU{i}:{k}:c"
            C.add_edges_from([(f"U{i}", a), (a, b), (b, c), (c, a), (b, f"PU{i}:{k}:d"),
                              (c, f"PU{i}:{k}:d"), (a, f"PU{i}:{k}:d")])

    # V-block: 4 vertices V_0..V_3 in a K_4 (internal deg 3) plus E_j (adds 2 -> deg 5)
    # Wait: let's keep V_j degree flexible so we can hit Q = 4, 6, 7 cleanly!
    # In a 4-cycle V_0-V_1-V_2-V_3-V_0 (deg 2) + E_j joined to V_j, V_{j+1}, W_{(-1)^j} (+2 -> deg 4)
    # Wait: for y at (U_0, V_0) and z at (U_1, V_1), we need V_0, V_1 to have identical degree Q
    # in C, AND for C - y ~= C - z we need an automorphism of C - {y, z} mapping (U_0, V_0) -> (U_1, V_1)!
    # Check: on V_0..V_3, shifting j -> j + 1 swaps W_{+1} <-> W_{-1}, while on U_0..U_{n-1}
    # shifting i -> i + 1 FIXES W_{+1} and W_{-1}!
    # Wait: if we also reflect U (i -> -i), that swaps W_{+1} <-> W_{-1} and maps U_0 -> U_0, U_1 -> U_{n-1}.
    # Even simpler: in stress.py, C - y has ONLY z (at U_1, V_1), and C - z has ONLY y (at U_0, V_0).
    # Wait: in stress.py, shifting U by +1 (fixes W_+, W_-) AND shifting V by +2 (fixes W_+, W_-) maps
    # (U_0, V_0) -> (U_1, V_2), NOT (U_1, V_1)! How did stress.py get C - y ~= C - z?
    # Because reflecting U (i -> 1 - i mod n) swaps U_0 <-> U_1 AND swaps W_{+1} <-> W_{-1}, while
    # shifting V (j -> j + 1 mod 4) swaps W_{+1} <-> W_{-1} AND maps V_0 -> V_1!
    # Wait: that maps (U_0, V_0) -> (U_1, V_1), AND maps (U_1, V_1) -> (U_0, V_2) != (U_0, V_0)!
    # So C - y (mark z at U_1, V_1) and C - z (mark y at U_0, V_0) ARE isomorphic via that map,
    # while (C, y) and (C, z) are NOT isomorphic (fixing the pair {y, z} can't map both)!
    # Brilliant!! Keep that EXACT V_0..V_3 + E_j symmetry!
    if q_ord_extra == -1:
        # Special low-degree V-block for Q = 4:
        # V_0..V_3 have NO cycle edges among themselves; only E_j (each V_j gets 2 edges from E_j, E_{j-1})
        # plus 1 edge to a hub K_4 gadget -> deg 3 before mark, deg 4 with mark!
        for j in range(4):
            C.add_edges_from([(f"E{j}", u) for u in (f"V{j}", f"V{(j + 1) % 4}", f"W{(-1) ** j}")])
            # Attach a K_4 (deg >= 3) leaf-gadget to V_j via 1 edge
            g = [f"QV{j}:{r}" for r in range(4)]
            C.add_edges_from(combinations(g, 2))
            C.add_edge(f"V{j}", g[0])
        # Now each V_j has degree 2 (from E) + 1 (from QV) = 3 in C - {y,z}, all ordinary!
        # With y attached to V_0 and z attached to V_1: d_C(V_0) = d_C(V_1) = 4, d_H(V_0) = 3, biv nbrs = 1!
        # Wait: V_2, V_3 have degree 3 (still ordinary, >= 3!).
    else:
        # Standard V-block: 4-cycle + E_j gives deg 4 in C - {y,z}, plus diagonals if wanted, plus q_ord_extra K_4 attachments.
        for j in range(4):
            C.add_edge(f"V{j}", f"V{(j + 1) % 4}")
            C.add_edges_from([(f"E{j}", u) for u in (f"V{j}", f"V{(j + 1) % 4}", f"W{(-1) ** j}")])
        for j in range(4):
            for k in range(q_ord_extra):
                g = [f"QV{j}:{k}:{r}" for r in range(4)]
                C.add_edges_from(combinations(g, 2))
                C.add_edge(f"V{j}", g[0])
        # Here each V_j has deg 4 + q_ord_extra in C - {y,z}, so d_C(V_0) = d_C(V_1) = 5 + q_ord_extra,
        # all ordinary except y (for V_0) and z (for V_1)!

    if add_adj_biv:
        # Add an adjacent bivalent pair attached to W_{+1} and W_{-1} symmetrically
        # (so B is NOT independent, and the U-reflection + V-shift automorphism STILL holds!)
        C.add_edges_from([("W1", "AB1"), ("AB1", "AB2"), ("AB2", "W-1")])

    # Attach marks y at (U_0, V_0) and z at (U_1, V_1)
    C.add_edge("y", "U0")
    C.add_edge("y", "V0")
    C.add_edge("z", "U1")
    C.add_edge("z", "V1")
    return C


def build_low_A5_core(n: int, a_biv: int, q_deg_in_C: int = 4, add_adj_biv: bool = True):
    """Build a connected core C with A = d_C(U0) = 5, Q = d_C(V0) = 4!
    Notice in the standard U-ring, U_i has: 2 cycle edges + 1 L_i edge + 2 P_{i:+-1} edges = 5 ordinary edges
    already! To get A = 5 with |N_C(U0) cap B| >= 3, we need d_H(U0) <= 2!
    So drop the U-cycle and L_i direct edge, and keep ONLY the P_{i:+-1} edges (or 1 edge to P)!
    Wait: let's design a super clean symmetric U-ring with d_H(U_i) in {1, 2} and a_biv in {2, 3}!
    """
    C = nx.Graph()
    # For each i in 0..n-1:
    #   - If a_biv == 2: d_H(U_i) = 2 (P_{i:+1}, P_{i:-1}), 2 bivalent arms B_{i:0}, B_{i:1} to L_i, plus mark -> A=5, |biv|=3, d_H(p)=2!
    #   - If a_biv == 3: d_H(U_i) = 1 (single P_i joined to U_i, L_i, W_{+1}, W_{-1}? Wait: reflection i->1-i must swap W_+ <-> W_-!)
    #     To make reflection i->1-i swap W_{+1} <-> W_{-1}, connect P_{i:t} to L_i and L_{(i+t)%n} and W_t, and connect U_i to L_i (1 ord edge)!
    if a_biv == 2:
        for i in range(n):
            for t in (-1, 1):
                C.add_edges_from([(f"P{i}:{t}", u) for u in (f"U{i}", f"L{(i + t) % n}", f"W{t}")])
            for j in range(2):
                C.add_edges_from([(f"B{i}:{j}", u) for u in (f"U{i}", f"L{i}")])
            # Give L_i an extra edge to L_{(i+1)%n} so L_i has deg >= 4
            C.add_edge(f"L{i}", f"L{(i + 1) % n}")
    elif a_biv == 3:
        # Coupled asymmetric ring on (M_i, L_i) so reflection i->1-i flips W1 <-> W-1
        # while shift i->i+1 fixes W1, W-1; each U_i has d_H(U_i)=1 (edge to M_i) and 3 biv arms to L_i!
        # With mark: d_C(U0)=5, d_H(U0)=1, |N_C(U0) cap B|=4!
        for i in range(n):
            C.add_edge(f"M{i}", f"M{(i + 1) % n}")
            C.add_edge(f"M{i}", f"L{i}")
            C.add_edge(f"U{i}", f"M{i}")
            for t in (-1, 1):
                C.add_edges_from([(f"P{i}:{t}", u) for u in (f"M{i}", f"L{(i + t) % n}", f"W{t}")])
            for j in range(3):
                C.add_edges_from([(f"B{i}:{j}", u) for u in (f"U{i}", f"L{i}")])
    else:
        raise ValueError("a_biv must be 2 or 3 for A=5")

    # V-block: each V_j has 2 edges to E_j, E_{j-1} + 1 edge to K_4 gadget -> deg 3 in C-{y,z}, all ordinary!
    # With mark y at V_0 and z at V_1: d_C(V_0) = d_C(V_1) = 4, d_H(V_0) = 3, |N_C(V_0) cap B| = 1!
    for j in range(4):
        C.add_edges_from([(f"E{j}", u) for u in (f"V{j}", f"V{(j + 1) % 4}", f"W{(-1) ** j}")])
        g = [f"QV{j}:{r}" for r in range(4)]
        C.add_edges_from(combinations(g, 2))
        C.add_edge(f"V{j}", g[0])

    if add_adj_biv:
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
    ids = {}
    lab = {}
    for u in G:
        sig = frozenset(G[u])
        lab[u] = ids.setdefault(sig, len(ids))
    W = nx.Graph()
    W.add_nodes_from(lab.values())
    W.add_edges_from((lab[u], lab[v]) for u, v in G.edges)
    nx.set_node_attributes(W, dict(Counter(lab.values())), "size")
    return W


def iso(G, H):
    return nx.vf2pp_is_isomorphic(reduce_twins(G), reduce_twins(H), node_label="size")


def signature(G):
    return sorted((G.degree[x], tuple(sorted(G.degree[i] for i in G[x]))) for x in G)


def check_prior_criteria(C, v):
    """Return dict of booleans for all five Dec 16 single-leaf criteria on (C, v)."""
    B = {u for u in C if C.degree[u] == 2}
    H = C.subgraph([u for u in C if u not in B])
    p, q = list(C[v])
    if C.degree[p] < C.degree[q]:
        p, q = q, p
    A, Q = C.degree[p], C.degree[q]
    biv_p = sum(1 for u in C[p] if u in B)
    biv_q = sum(1 for u in C[q] if u in B)
    dH_p = H.degree[p] if p in H else 0
    dH_q = H.degree[q] if q in H else 0

    B_indep = all(C.subgraph(B).degree[u] == 0 for u in B)
    H_degs = sorted(set(dict(H.degree).values()))
    no_consec_H = all(b - a > 1 for a, b in zip(H_degs, H_degs[1:]))

    # 1. Closure.md: exists u in {p, q} with deg >= 5, other != deg - 1, biv >= 3
    closure_ok = any(
        C.degree[i] >= 5 and C.degree[j] != C.degree[i] - 1
        and sum(1 for u in C[i] if u in B) >= 3
        for i, j in [(p, q), (q, p)]
    )
    # 2. Gap.md global: B independent and no consecutive degrees in H
    gap_global_ok = B_indep and no_consec_H
    # 3. Isolated.md: B independent and min-degree neighbor isolated in H
    isolated_ok = B_indep and (dH_q == 0)
    # 4. Arms.md: exists u in {p, q} with d_C(u) >= 2 d_H(u) + 3 and d_C(u) - 1 != d_C(other)
    arms_ok = any(
        C.degree[i] >= 2 * (H.degree[i] if i in H else 0) + 3
        and C.degree[i] - 1 != C.degree[j]
        and (C.degree[i] > 3 or B_indep)
        for i, j in [(p, q), (q, p)]
    )
    # 5. Paired.md: sum_{eligible u} (a_u - 1 - r_u) / r_u >= 1
    sigma = 0.0
    for i, j in [(p, q), (q, p)]:
        a_u = C.degree[i]
        r_u = 1 + (H.degree[i] if i in H else 0)
        e_u = a_u - 1 - r_u
        if a_u >= 5 and a_u - 1 != C.degree[j] and e_u > 0:
            sigma += e_u / r_u
    paired_ok = sigma >= 1.0 - 1e-12

    # 6. OUR NEW THEOREM (Consecutive Closure):
    # A >= 5, Q == A - 1, |N_C(p) cap B| >= 3, d_H(p) not in {d_H(q), d_H(q) + 1}
    new_thm_ok = (
        A >= 5 and Q == A - 1 and biv_p >= 3
        and dH_p != dH_q and dH_p != dH_q + 1
    )

    return {
        "A": A, "Q": Q, "biv_p": biv_p, "biv_q": biv_q,
        "dH_p": dH_p, "dH_q": dH_q,
        "B_indep": B_indep,
        "closure_ok": closure_ok,
        "gap_global_ok": gap_global_ok,
        "isolated_ok": isolated_ok,
        "arms_ok": arms_ok,
        "paired_ok": paired_ok,
        "new_thm_ok": new_thm_ok,
    }


def extract_deck_invariants(G):
    """Independently extract (A, Q), (d_H(p), d_H(q)), and L-degree histogram
    using ONLY the unlabeled ordinary edge deck of G (no knowledge of labels!)."""
    cards = [sub(G, e) for e in G.edges]
    # 1. Isolate card -> core C
    iso_cards = [c for c in cards if sum(1 for u in c if c.degree[u] == 0) == 1]
    assert len(iso_cards) == 1
    C_rec = iso_cards[0].copy()
    isolates = [u for u in C_rec if C_rec.degree[u] == 0]
    C_rec.remove_nodes_from(isolates)
    # 2. Rooted cards: no isolate, unique leaf, leaf's neighbor has degree 2
    rooted = []
    for c in cards:
        if any(c.degree[u] == 0 for u in c):
            continue
        leaves = [u for u in c if c.degree[u] == 1]
        if len(leaves) != 1:
            continue
        lf = leaves[0]
        mk = next(iter(c[lf]))
        if c.degree[mk] != 2:
            continue
        other = [u for u in c[mk] if u != lf][0]
        c_minus = c.copy()
        c_minus.remove_nodes_from([lf, mk])
        root_deg = c_minus.degree[other]  # = original core deg - 1
        dH_root = sum(1 for w in c_minus[other] if c_minus.degree[w] >= 3)
        rooted.append((root_deg + 1, dH_root))
    assert len(rooted) == 2
    rooted.sort(reverse=True)
    (A_rec, dHp_rec), (Q_rec, dHq_rec) = rooted
    # 3. H-degree histogram from C_rec -> L-degree histogram
    H_nodes = [u for u in C_rec if C_rec.degree[u] >= 3]
    H_sub = C_rec.subgraph(H_nodes)
    L_hist = Counter(dict(H_sub.degree).values())
    L_hist[2] += 1  # the mark v
    # increment one copy of dHp_rec and one copy of dHq_rec
    L_hist[dHp_rec] -= 1
    L_hist[dHp_rec + 1] += 1
    L_hist[dHq_rec] -= 1
    L_hist[dHq_rec + 1] += 1
    L_hist = Counter({k: v for k, v in L_hist.items() if v > 0})
    return (A_rec, Q_rec), (dHp_rec, dHq_rec), L_hist


def verify_pair(C, label):
    assert nx.is_connected(C)
    assert min(dict(C.degree).values()) >= 2
    assert C.degree["y"] == 2 and C.degree["z"] == 2
    assert iso(sub(C, "y"), sub(C, "z")), f"{label}: C-y !~= C-z"

    info_y = check_prior_criteria(C, "y")
    info_z = check_prior_criteria(C, "z")
    assert info_y == info_z, f"{label}: info mismatch {info_y} vs {info_z}"
    assert info_y["new_thm_ok"], f"{label}: new theorem failed! {info_y}"
    for key in ("closure_ok", "gap_global_ok", "isolated_ok", "arms_ok", "paired_ok"):
        assert not info_y[key], f"{label}: prior criterion {key} already applied! {info_y}"

    G, H = C.copy(), C.copy()
    G.add_edge("x", "y")
    H.add_edge("x", "z")
    assert signature(G) == signature(H), f"{label}: parent signatures differ"
    assert not iso(G, H), f"{label}: G ~= H (trivial pair!)"

    # Verify deck-extracted invariants agree with direct ground truth on BOTH G and H
    for name, X, mk in [("G", G, "y"), ("H", H, "z")]:
        (A_r, Q_r), (dHp_r, dHq_r), L_hist_r = extract_deck_invariants(X)
        assert (A_r, Q_r) == (info_y["A"], info_y["Q"])
        assert (dHp_r, dHq_r) == (info_y["dH_p"], info_y["dH_q"])
        L_nodes = [u for u in X if X.degree[u] >= 3]
        L_true = Counter(dict(X.subgraph(L_nodes).degree).values())
        assert L_hist_r == L_true, f"{label} ({name}): L_hist mismatch {L_hist_r} vs {L_true}"

    # Exhibit an actual card of G absent from the entire ordinary edge deck of H
    piles = {}
    for f in H.edges:
        hc = sub(H, f)
        piles.setdefault(tuple(signature(hc)), []).append(hc)
    e0 = ("U0", "B0:0")
    sep_edge = None
    for e in [e0] + [ed for ed in G.edges if ed != e0 and ed != (e0[1], e0[0])]:
        gc = sub(G, e)
        if not any(iso(gc, hc) for hc in piles.get(tuple(signature(gc)), [])):
            sep_edge = e
            break
    assert sep_edge is not None, f"{label}: NO SEPARATING CARD FOUND!"

    rec = {
        "label": label,
        "n_vertices": len(G),
        "m_edges": G.number_of_edges(),
        "A": info_y["A"],
        "Q": info_y["Q"],
        "dH_p": info_y["dH_p"],
        "dH_q": info_y["dH_q"],
        "biv_p": info_y["biv_p"],
        "biv_q": info_y["biv_q"],
        "B_indep": info_y["B_indep"],
        "prior_covered": False,
        "separating_card_edge": list(sep_edge),
    }
    print(
        f"{label:24s} |V|={rec['n_vertices']:3d} |E|={rec['m_edges']:3d} "
        f"(A,Q)=({rec['A']},{rec['Q']}) (dH_p,dH_q)=({rec['dH_p']},{rec['dH_q']}) "
        f"biv=({rec['biv_p']},{rec['biv_q']}) sep={sep_edge}",
        flush=True,
    )
    return rec


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled (without -O)")
    results = []

    # Family 1: (A, Q) = (8, 7), (dH_p, dH_q) = (5, 6), r_q = r_p + 1 (exact descent branch!)
    # U_i has 5 ordinary nbrs + a_biv=2 biv arms + mark = 8 (|biv_p|=3, dH_p=5).
    # V_j has 4 + q_ord_extra=2 = 6 ordinary nbrs + mark = 7 (|biv_q|=1, dH_q=6).
    for n in range(3, 8):
        C = build_consecutive_core(n=n, a_biv=2, q_ord_extra=2, p_ord_extra=0)
        results.append(verify_pair(C, f"A8Q7_descent_n{n}"))

    # Family 2: (A, Q) = (9, 8), (dH_p, dH_q) = (5, 7), |dH_q - dH_p| = 2 (direct gap branch!)
    # U_i has 5 ordinary nbrs + a_biv=3 biv arms + mark = 9 (|biv_p|=4, dH_p=5).
    # V_j has 4 + q_ord_extra=3 = 7 ordinary nbrs + mark = 8 (|biv_q|=1, dH_q=7).
    for n in range(3, 8):
        C = build_consecutive_core(n=n, a_biv=3, q_ord_extra=3, p_ord_extra=0)
        results.append(verify_pair(C, f"A9Q8_gap2_n{n}"))

    # Family 3: (A, Q) = (5, 4), (dH_p, dH_q) = (2, 3), r_q = r_p + 1 at minimum A=5, Q=4!
    for n in range(3, 8):
        C = build_low_A5_core(n=n, a_biv=2)
        results.append(verify_pair(C, f"A5Q4_descent_n{n}"))

    # Family 4: (A, Q) = (5, 4), (dH_p, dH_q) = (1, 3), |dH_q - dH_p| = 2 at minimum A=5, Q=4!
    for n in range(3, 8):
        C = build_low_A5_core(n=n, a_biv=3)
        results.append(verify_pair(C, f"A5Q4_gap2_n{n}"))

    # Family 5: (A, Q) = (9, 8), (dH_p, dH_q) = (5, 6), biv=(4, 2) -> q ALSO has an unmarked bivalent!
    # Still fails Closure.md (biv_q=2 < 3 and A-1=Q), Arms.md, Paired.md, Gap.md, Isolated.md!
    for n in range(3, 8):
        C = build_consecutive_core(n=n, a_biv=3, q_ord_extra=2, p_ord_extra=0)
        # Add 1 unmarked bivalent arm at each V_j to a symmetric hub Z (so biv_q = 2, Q = 8, dH_q = 6)
        for j in range(4):
            C.add_edges_from([(f"D{j}", u) for u in (f"V{j}", "Z")])
        results.append(verify_pair(C, f"A9Q8_biv42_n{n}"))

    print(f"ALL VERIFIED PAIRS: {len(results)} / {len(results)}")
    with open("stress_consecutive_results.json", "w", encoding="utf-8") as f:
        json.dump({"verified_count": len(results), "pairs": results}, f, indent=2)


if __name__ == "__main__":
    main()
