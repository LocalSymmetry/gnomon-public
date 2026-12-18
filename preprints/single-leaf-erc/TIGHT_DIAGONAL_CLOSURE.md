# Tight-Diagonal Closure via Triangles and Minimum-Degree-Three Subgraphs

Research note · 17 December 2026 · Attacks the tight diagonal residual ($Q = A - 1$, $d_H(p) = d_H(q)$) left open by `Closure.md` and `CONSECUTIVE_CLOSURE.md`.

## 1. Theorem

Let $C$ be a finite connected simple graph of minimum degree at least two, $B = \{u \in V(C) : d_C(u) = 2\}$, and $H = C - B$. Let $v \in B$ have neighbors $p, q$ with $A = d_C(p)$ and $Q = d_C(q)$. Assume
$$
A \ge 5,\qquad Q = A - 1,\qquad |N_C(p) \cap B| \ge 3,\qquad d_H(p) = d_H(q).
$$
For any vertex $u \in V(H)$, write $t_H(u)$ for the number of triangles in $H$ containing $u$, and for any finite simple rooted graph $(F, r_F)$ with minimum degree $\delta(F) \ge 3$, write $c_F(H, u)$ for the number of subgraphs (or, identically, induced subgraphs) of $H$ isomorphic as rooted graphs to $(F, r_F)$ with root at $u$.

**Theorem (Tight-Diagonal Closure).** Assume either:
1. $t_H(p) \ne t_H(q)$, or
2. $c_F(H, p) \ne c_F(H, q)$ for some finite simple rooted graph $(F, r_F)$ with $\delta(F) \ge 3$.

Then the ordinary spanning edge deck determines the graph $G$ obtained by adjoining a single leaf $x$ at $v$. Connectedness of $C$, independence of $B$, and a degree gap in $H$ are not required.

**Scope of this extension:** In the consecutive strip $A \ge 5, Q = A - 1, |N_C(p) \cap B| \ge 3$, this closes every tight-diagonal instance ($d_H(p) = d_H(q) = A - 3$, $|N_C(p) \cap B| = 3$, $|N_C(q) \cap B| = 2$, including $(5, 4, 2, 2)$) in which $p$ and $q$ are distinguished in $H$ by triangle count or by any rooted subgraph of minimum degree at least $3$. Note that at $(5, 4, 2, 2)$, condition 2 is vacuous (since $d_H(p) = d_H(q) = 2 < 3$) and only triangle count applies. Every instance in the strip not settled by this Theorem, `CONSECUTIVE_CLOSURE.md`, `Closure.md`, or `Arms.md` lies in one of the following classes, parts of which `Gap.md` settles when its further conditions hold: (i) the doubly-tied tight diagonal where $d_H(p) = d_H(q) = A - 3$, $t_H(p) = t_H(q)$, and $c_F(H, p) = c_F(H, q)$ for every $(F, r_F)$ with $\delta(F) \ge 3$; (ii) the low-degree diagonal tuple $(5, 4, 1, 1)$ (where $d_H = 1$ admits neither triangles nor $\delta \ge 3$ subgraphs); and (iii) the single off-diagonal point $(5, 4, 2, 1)$.

## 2. Proof

Assume for contradiction that two nonisomorphic parents $G, G^*$ have identical multisets of spanning single-edge deletion cards.

Let $\Phi(K, u)$ denote our distinguishing invariant: either $\Phi(K, u) = t_K(u)$ (in branch 1) or $\Phi(K, u) = c_F(K, u)$ for the fixed rooted graph $(F, r_F)$ with $\delta(F) \ge 3$ (in branch 2). By hypothesis, $\Phi(H, p) \ne \Phi(H, q)$.

### Step 1. Exact deck invariants and invariance across degree-2 mark removal

Exactly as in Step 1 of `CONSECUTIVE_CLOSURE.md` (which uses only $A \ge 5, Q = A - 1$):
- $m \ge 10$, both rivals have no isolates, a unique leaf $x$, common core $C$ up to isomorphism, mark core degree $2$, common parent degree histogram, and nonadjacent mark neighbors ($pq \notin E(C)$);
- the two cards with no isolate, unique leaf, and leaf-neighbor degree $2$ are strictly $G - vq$ and $G - vp$; dropping leaf and mark yields $(C - v, p)$ (root degree $A - 1$) and $(C - v, q)$ (root degree $A - 2$);
- because $A - 1 \ge 4$ and $A - 2 \ge 3$, $\{u \in V(C - v) : d_{C-v}(u) \ge 3\} = V(H)$ identically. Restricting $(C - v, p)$ and $(C - v, q)$ to $V(H)$ recovers the **ordered** rooted isomorphism types $([(H, p)], [(H, q)])$ — and in particular the ordered pairs $(d_H(p), d_H(q)) = (r - 1, r - 1)$ and $(\Phi(H, p), \Phi(H, q))$ — as exact deck invariants, together with the degree histogram of $L = G[V(H) \cup \{v\}]$ (where $r = 1 + d_H(p) = 1 + d_H(q) \le A - 2$).

**Key Local Invariance Lemma.** Let $M$ be any finite simple graph and $u_0 \in V(M)$ a vertex of degree $2$ in $M$ whose two neighbors in $M$ are nonadjacent. Then for every $u \in V(M) \setminus \{u_0\}$,
$$
\Phi(M - u_0, u) = \Phi(M, u).
$$
*Proof.* For $\Phi = t$ (triangles), $u_0$ has degree $2$ with nonadjacent neighbors, so $u_0$ lies in zero triangles of $M$. For $\Phi = c_F$ with $\delta(F) \ge 3$, any subgraph of $M$ isomorphic to $F$ has minimum degree at least $3$ and therefore cannot contain the degree-$2$ vertex $u_0$. In both cases, the subgraphs of $M$ counted by $\Phi$ are identically the subgraphs of $M - u_0$ counted by $\Phi$. $\square$

In particular, in **every** labeled copy of either rival parent (with mark $v'$, high-degree graph $L'$, and ordinary graph $H' = L' - v'$), the mark $v'$ has degree $2$ in $L'$ with nonadjacent neighbors, so $\Phi(L', u) = \Phi(H', u)$ for every $u \in V(H')$.

### Step 2. Exterior moves exclude the $qy$ flip and preserve $L$

In any labeled copy of either rival (mark $v$, leaf $x$, degree-$A$ neighbor $p$, degree-$(A-1)$ neighbor $q$), take an unmarked bivalent neighbor $y \in B \setminus \{v\}$ of $p$ with other neighbor $s$, and delete $py$. As in Step 2 of `CONSECUTIVE_CLOSURE.md`, an opposite repair cannot be disjoint from $\{x, y\}$ and cannot be $xy$.

Suppose an opposite repair keeps $x$ as the leaf at $v$ and adds $yt$. Then $t \notin \{x, v\}$, and restoring neighbor degrees $\{A, A - 1\}$ at $v$ forces $t \in \{p, q\}$, hence $t = q$ (with $qy \notin E(G)$). In $G' = G - py + qy$, both $p$ and $q$ remain in $V(H')$ (degrees $A - 1 \ge 4$ and $A \ge 5$), so $B' = B$ and $H' = H$ identically. Yet in $G'$, $q$ is now the degree-$A$ neighbor of $v$ and $p$ is the degree-$(A-1)$ neighbor, yielding the ordered invariant $(\Phi(H, q), \Phi(H, p)) \ne (\Phi(H, p), \Phi(H, q))$, a contradiction.

Hence every opposite repair of $G - py$ retains $y$ as the leaf at $s$ (the new mark) and adds $xt$ with card degree $d_{G-py}(t) = A - 1 \ge 4$. Since $d_{G'}(t) = A \ge 5 > 3 = d_{G'}(s)$, we have $s \ne t$ and $d_G(s) = 3$ (so $s \in V(H) \subset V(L)$; in particular, no chosen center has a path through two consecutive unmarked bivalents). Both edited edges meet $E = (B \setminus \{v\}) \cup \{x\}$, so $V(L)$ and $L$ are unchanged, and total degrees inside $V(L)$ change only within $\{A - 1, A\}$ (both at least $4$, leaving every degree-$3$ vertex at degree $3$).

### Step 3. Minimal sink component and pairwise disjointness

Form the finite directed graph of exterior-move opposite repairs on all labeled copies of $G, G^*$ on a fixed vertex set $V$. Every state has out-degree $\ge 2$ (from $\ge 2$ unmarked bivalent neighbors of $p$) and every move changes the mark, so a sink strongly connected component exists and has at least $2$ marks. Choose a sink SCC minimizing the number $|S|$ of distinct marks appearing in it. Let $P$ be the set of degree-$A$ neighbors of marks in the sink, and $Q_{\mathrm{set}}$ the set of degree-$(A-1)$ neighbors of marks in the sink.

Since $L$ is constant across the sink, by the Key Local Invariance Lemma:
- every $s \in S$ has $d_L(s) = 2$ and constant total degree $3$;
- every $b \in P$ has $d_L(b) = r \le A - 2$, total degree in $\{A - 1, A\}$, and $\Phi(L, b) = \Phi(H, p)$;
- every $z \in Q_{\mathrm{set}}$ has $d_L(z) = r \le A - 2$, total degree in $\{A - 1, A\}$, and $\Phi(L, z) = \Phi(H, q)$.

Because $A - 1 \ge 4 > 3$ and $\Phi(H, p) \ne \Phi(H, q)$, the sets **$S$, $P$, and $Q_{\mathrm{set}}$ are pairwise disjoint**.

Facts 1 and 2 hold verbatim from Step 3 of `CONSECUTIVE_CLOSURE.md`: in any state of the sink, every unmarked $s \in S$ has a unique exterior neighbor $y$ whose other neighbor lies in $P$, and every bivalent exterior neighbor of any $b \in P$ has its other neighbor in $S$. Because the leaf $x$ is adjacent only to $v \in S$ and $S \cap P = \emptyset$, we have $N_G(b) \cap E = N_G(b) \cap (B \setminus \{v\})$ for every $b \in P$, so total exterior arms at $P$ equals $|S| - 1$. Every $b \in P$ has at least $(A - 1) - r \ge 1$ exterior arm, so $|P| \le |S| - 1 < |S|$. Since $\Phi(L, p_s) \ne \Phi(L, q_s)$, each $s \in S$ has a unique $L$-neighbor in $P$, so pigeonhole forces some $p \in P$ adjacent in $L$ to two distinct marks $v, s \in S$ (and $r = d_L(p) \ge 2$).

### Step 4. Interior cut $ps$ (no Step 5 descent needed)

Fix a state $G$ in the sink marking $v$ (neighbors $p \in P$ of degree $A$, $q \in Q_{\mathrm{set}}$ of degree $A - 1$), with unmarked $s \in S \setminus \{v\}$ adjacent in $L$ to $p$ and $z \in Q_{\mathrm{set}}$, and unique exterior arm $s, y, b$ ($b \in P$). Note that because $p, z$ are the two neighbors of mark $s$ in some state of the sink, **$pz \notin E(L)$**.

Delete $ps$. The leaf $x$ stays unique (fixing $v$ and its neighbors $p, q$, both card degree $A - 1$), and comparing degree histograms forces any opposite repair to add $uw$ with $u \in \{p, q\}$ and $w \in (B \setminus \{v\}) \cup \{s\}$ ($uw \notin E(G)$).

#### Case 4a. Excluding any cross-endpoint repair $qw$

Suppose the repair adds $qw$, giving $G' = G - ps + qw$ (where $q$ is the new degree-$A$ neighbor of $v$ and $p$ is the new degree-$(A-1)$ neighbor).
- If $w = s$ ($qs \notin E(G)$): then $V(H') = V(H)$ and $d_{H'}(p) = d_H(p) - 1 < d_H(p) = d_H(q)$, contradicting $d_{H'}(p) = d_H(q)$.
- If $w \in B \setminus \{v\}$: then $V(H') = (V(H) \setminus \{s\}) \cup \{w\}$, so
  $$
  d_{H'}(p) = d_H(p) - 1 + \mathbf{1}_{pw \in E(G)},\qquad
  d_{H'}(q) = d_H(q) + 1 - \mathbf{1}_{qs \in E(G)}.
  $$
  Since $d_H(p) = d_H(q) = d_{H'}(p) = d_{H'}(q)$, we must have **$pw \in E(G)$** and **$qs \in E(G)$** (i.e. $z = q$).
  - **If $w = y$:** In $G$, $s$ had $H$-neighbors $\{p, q\}$ only (its third neighbor was $y \in B$). In $G' = G - ps + qy$, $s$ drops to $B'$ and $y$ enters $H'$ with $H'$-neighbors $\{p, q\}$ only (its third neighbor is $s \in B'$). Thus the bijection fixing $V(H) \setminus \{s\}$ and sending $s \mapsto y$ is a graph isomorphism $H \xrightarrow{\sim} H'$ that **fixes both $p$ and $q$**. Consequently $\Phi(H', q) = \Phi(H, q) \ne \Phi(H, p)$, contradicting that $q$ is the degree-$A$ neighbor of $v$ in $G'$.
  - **If $w \ne y$:** Since $pw \in E(G)$ and $w \in B \setminus \{v\}$, Fact 2 implies that the other neighbor $s_w$ of $w$ in $G$ belongs to $S$. Because $w \ne y$ (and $s$'s sole exterior neighbor is $y$), $s_w \ne s$; and $s_w \ne v$ since $v$ has only ordinary neighbors. Thus $s_w \in V(H) \setminus \{s, p, q\}$. In $G' = G - ps + qw$, removing $s$ deletes $2$ edges of $H$ ($ps, qs$), while promoting $w$ adds $3$ edges of $H'$ ($pw, qw, w s_w$). Hence $|E(H')| = |E(H)| + 1 \ne |E(H)|$, contradicting $H' \cong H$.

Thus every opposite repair of $G - ps$ has the form $pw$ with $w \in B \setminus \{v\}$.

#### Case 4b. Excluding $pw$ with $w = y$ (immediate histogram contradiction)

Suppose the repair adds $py$. Then $b \ne p$ (since $py \notin E(G)$) and **$b \ne z$** (since $b \in P, z \in Q_{\mathrm{set}}$, and $P \cap Q_{\mathrm{set}} = \emptyset$). In $L'$, $y$ replaces $s$ (both have $L$-degree $2$), $p$ retains $L'$-degree $r$, $z$ drops from $r$ to $r - 1$, $b$ rises from $r$ to $r + 1$, and all other $L$-degrees are unchanged. By invariance of the $L$-degree histogram, $\{\!\{r, r\}\!\} = \{\!\{r - 1, r + 1\}\!\}$, which is impossible (`ConsecutiveClosure.zs_zy_interior_impossible`).

#### Case 4c. Excluding $pw$ with $w \ne y$

As in Case 4b of `CONSECUTIVE_CLOSURE.md`, $w$ is nonadjacent in $C$ to $p, v, s, y$, entering $s$ into $B'$ creates one $B'$-edge $sy$, so removing $w$ from $B$ forces $N_C(w) = \{d, a\}$ with $d \in B \setminus \{v, y\}$ and $a \in V(H) \setminus \{p, s\}$. By Fact 2, neither $w$ nor $d$ has a neighbor in $P$ ($a \notin P$); by Fact 1, $a \notin S$ (and $d$ has no neighbor in $S$).

**Crucial claim: $\Phi(L', u') = \Phi(L, u')$ for EVERY $u' \in V(L) \setminus \{s\}$ (both when $a = z$ and when $a \ne z$).**
- **Branch 2 ($\Phi = c_F$ with $\delta(F) \ge 3$):** Because $d_L(s) = 2 < 3$ and $d_{L'}(w) = 2 < 3$, neither $s$ nor $w$ can belong to any subgraph of minimum degree at least $3$. Since $L$ and $L'$ induce the exact same edges on $V(L) \setminus \{s\} = V(L') \setminus \{w\}$, the subgraphs isomorphic to $F$ in $L$ and in $L'$ are literally identical! Hence $c_F(L', u') = c_F(L, u')$ for every $u' \in V(L) \setminus \{s\}$.
- **Branch 1 ($\Phi = t$, triangle count):** Because $pz \notin E(L)$, deleting $s$ (whose only $L$-neighbors are $p, z$) destroys **zero** triangles of $L$. Adding $w$ (whose only $L'$-neighbors are $p, a$) creates $\mathbf{1}_{pa \in E(L)}$ new triangle, namely $pwa$, which increases the triangle count at $p$ and $a$ by $\mathbf{1}_{pa \in E(L)}$ and changes no other vertex's triangle count. Yet in $G' = G - ps + pw$, $v$ is still the mark and $p$ is still its degree-$A$ neighbor, so by the Key Local Invariance Lemma and deck invariance,
  $$
  t_L(p) = t_H(p) = t_{H'}(p) = t_{L'}(p) = t_L(p) + \mathbf{1}_{pa \in E(L)},
  $$
  forcing $\mathbf{1}_{pa \in E(L)} = 0$, i.e. $pa \notin E(L)$! Thus **zero** triangles are created or destroyed between $L$ and $L'$, so $t_{L'}(u') = t_L(u')$ for every $u' \in V(L) \setminus \{s\}$.

Now set $T = S \setminus \{s\}$. Since $N_{L'}(w) = \{p, a\}$ is disjoint from $S$, every $u \in T$ retains its exact two $L$-neighbors $p_u \in P$ and $q_u \in Q_{\mathrm{set}}$ in $L'$. By the crucial claim above,
$$
\Phi(L', p_u) = \Phi(L, p_u) = \Phi(H, p) \qquad\text{and}\qquad \Phi(L', q_u) = \Phi(L, q_u) = \Phi(H, q) \ne \Phi(H, p).
$$
Therefore, in **any** valid rival parent $G_k$ reached from $G'$ by exterior moves (which keep $L'$ fixed), if a vertex $u \in T$ is marked, its chosen (degree-$A$) neighbor MUST satisfy $\Phi(L', \cdot) = \Phi(H, p)$ (by the Key Local Invariance Lemma) and therefore MUST be $p_u \in P$ (never $q_u \in Q_{\mathrm{set}}$!). Note this holds identically whether $a = z$ or $a \ne z$.

In $G'$, $N_{G'}(s) = \{z, y\}$ has no neighbor in $P$ ($z \in Q_{\mathrm{set}}$ and $Q_{\mathrm{set}} \cap P = \emptyset$), and no arm at $P$ leads to $w$ because $w$'s sole exterior neighbor $d$ has no neighbor in $P$. Thus every exterior arm at $P$ leads into $T$ except the single blocked arm $b, y, s$ (with consecutive exterior bivalents $y, s$; since $z \notin P$ is never a chosen center for $T$, $s$ stays bivalent adjacent to $y, z$, and reaching a state where $b$ is a chosen center — including $G'$ itself if $b = p$ — contradicts Step 2 immediately on cutting $by$). Moreover, every $u \in T$ maintains constant $d_{G_k}(u) = 3$ and $d_{L'}(u) = 2$ (unique exterior neighbor in $G_k$, preventing any other arm at $P$ from meeting the newly marked vertex), and $d_{G_k}(w) = 3 < A - 1$ ensures no added edge attaches to $w$. Starting from $v \in T$, induction confines every future mark reachable by exterior moves from $G'$ strictly to $T$ (and adds new arms at $P$ only pointing to old marks in $T$). Hence any sink SCC reachable from $G'$ has at most $|T| = |S| - 1$ marks, contradicting minimality. This completes the proof. $\blacksquare$

## 3. Verification and Scope

1. **Adversarial stress tests (`stress_tight_diagonal.py`, `stress_tight_diagonal.log`):** Explicit coupled-cycle nonisomorphic pairs on the tight diagonal strictly failing **all six** prior single-leaf criteria (`Gap.md`, `Isolated.md`, `Arms.md`, `Paired.md`, `Closure.md`, AND `CONSECUTIVE_CLOSURE.md`), testing:
   - Branch 1 ($t_H(p) \ne t_H(q)$) at $(A, Q) = (8, 7), d_H = (5, 5), \mathrm{biv} = (3, 2)$ and at $(A, Q) = (5, 4), d_H = (2, 2), \mathrm{biv} = (3, 2)$;
   - Branch 2 (triangle-free $t_H(p) = t_H(q) = 0$, separated by $K_{3,3}$ count $c_{K_{3,3}}(H, p) \ne c_{K_{3,3}}(H, q)$!) at $(A, Q) = (8, 7), d_H = (5, 5), \mathrm{biv} = (3, 2)$.
2. **Scope boundary:** Paper graph-theoretic proof (audited by a clean-context referee); general ERC, doubly-tied tight-diagonal graphs ($d_H(p) = d_H(q) = A - 3$, $t_H(p) = t_H(q)$, equal $\delta \ge 3$ subgraph counts), $(5, 4, 1, 1)$, $(5, 4, 2, 1)$, lower degrees $A \le 4$, fewer than $3$ bivalent neighbors, multiple leaves, and leafless graphs remain open.
