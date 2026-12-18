# Pairwise Disjoint Shortest $3$-Bridges, Complete Exclusion of $C_{\mathrm{dist}}$, and Universal Metric Separations in Regime 1 of the Edge Reconstruction Conjecture

Research note · 18 December 2026 · Manuscript 1A (Paper #22), executing earlier (`xhigh`) Round 6 Priority 1A with three completely elementary, 100% computer-free, **parameter-free** theorems for Regime 1 (connected $\{\delta, \delta+1\}$-bidegreed finite simple graphs at the sole surviving minimum bridge length $\rho = 3$, **all $\delta \ge 2$, all $q \ge \delta + 1$, arbitrary $\mu_3 \ge 1$**):

1. **Theorem 1 (Bridge Intersections & Bridge-Degree Regularity):** Any two distinct shortest $3$-bridges share at most a single minimum endpoint (never an interior vertex or both endpoints); under full $S_4$-alternating bridge-fiber symmetry `(S4-ALT)` and common $\mu_3$, the four distance-$2$ block-link counts on every marked complement coincide ($c_0 = c_1 = c_2 = c_3 =: c$), forcing every connected component of the actual shortest-$3$-bridge graph $J_X$ to be regular.
2. **Theorem 2 (Complete Unconditional Exclusion of Distance-$2$ Pairs & Pairwise Vertex-Disjointness of Shortest $3$-Bridges):** For **every** marked bridge complement $(X, P) \in \mathscr{M}$, $C_{\mathrm{dist}}(K_P) = \varnothing$ (equivalently $\operatorname{dist}_{K_P}(a, b) \ge 3$ for all distinct $a, b \in W_P$, forcing $D_* \ge 3$). Consequently, **all $\mu_3$ shortest $3$-bridges of every $X \in \operatorname{supp}(f)$ are pairwise vertex-disjoint** ($J_X$ is a matching of size $\mu_3 \le \lfloor q / 2 \rfloor$, and every other shortest $3$-bridge lies wholly inside $K_P$).
3. **Theorem 3 (Universal Metric Separations, Exclusion of Endpoint-to-Endpoint Teleportation for Arbitrary $\mu_3 \ge 1$, Bridge-to-Bridge Separation $\ge D_* + 2$ for All $D_* \ge 3$, and Isolated Disjoint $(3, 4)$-Path Exchanges):**
   - **(3.1)** Occupied-any boundary separation ($\operatorname{dist}_{K_P}(u, v) \ge D_* \ge 3$ whenever at least one of $u, v \in W_P$ is attached) and the bridge-excursion lower bound $\ge D_* + 2$ in $X - E(P)$;
   - **(3.2)** Universal exclusion of endpoint-to-endpoint teleportation for arbitrary $\mu_3 \ge 1$ ($R_y(X, P) = R_y^{\mathrm{iso}}(X, P) = \{t^*\} \ne \varnothing$ at every minimizing witness $(X, P, u, v)$);
   - **(3.3)** Unconditional bridge-to-bridge separation $\operatorname{dist}_X(V(P), V(Q)) \ge D_* + 2$ for **all $D_* \ge 3$** (correcting a false "destroys $Q$" step in Design Note (Round 6) §II.2 via an exact $K'_{Q_1} = X_1 - V(Q_1)$ identity at $D_* \ge 4$ and a double application of Part 3.2 at $D_* = 3$);
   - **(3.4)** Every minimizing witness $(X, P, u, v)$ automatically has an **isolated** residual endpoint $v$ ($\deg_{J_X}(v) = 0$) and induces a $9$-vertex disjoint $(3, 4)$-path exchange $V_0 = V(P) \sqcup V(L_4)$ whose $4$-edge path $L_4 = (v, y, c_2, c_3, t^*)$ joins two distinct isolated minimum vertices, is vertex-disjoint from and sends zero edges to every shortest $3$-bridge of $X$, and yields the sharp bridge cap $\mu_3 \le \lfloor (q - 2) / 2 \rfloor$ — immediately closing all $q = 4$ (all $\delta \ge 2$, all $\mu_\rho \ge 1$) and $(\delta, q) \in \{(2, 5), (3, 5)\}$ (all $\mu_\rho \ge 1$) unconditionally.

Built directly on `RECTANGULAR_MINBRIDGE_FIBERS_ERC.md`, `MINSTAR_MATCHING_AND_ASYMPTOTIC_REGIME1_ERC.md`, `GLOBAL_CONTRACTION_AND_GENERAL_WALLS_ERC.md`, and `TWO_PATH_EXCHANGE_ERC.md`. Every proof below is 100% computer-free; independent finite falsification checks are recorded in `exp45_bridge_regularity_and_cdist.py` (§3).

---

## 1. Setup, Standing Hypotheses, and Main Theorems

### 1.1. Standing Regime 1 hypotheses at $\rho = 3$ and signed-kernel scope

Let $V$ be a finite vertex set ($|V| \ge 4$) and let $\delta \ge 2$, $q \ge \delta + 1$, $m \ge 4$, $\mu_3 \ge 1$ be integers. We track three exact hypothesis tiers (matching `GLOBAL_CONTRACTION_AND_GENERAL_WALLS_ERC.md` §1.1 and `TWO_PATH_EXCHANGE_ERC.md` §1):

- **Signed Regime-1 Kernel at $\rho = 3$ — `(SK3)`:** $f : \mathcal{G}_m(V) \to \mathbb{R}$ is a nonzero real-valued edge-deletion kernel ($\sum_{e \in \binom{V}{2} \setminus E(Z)} f(Z + e) = 0$ for every $Z \in \mathcal{G}_{m-1}(V)$) such that every $X \in \operatorname{supp}(f)$ is connected, $\{\delta, \delta+1\}$-bidegreed with $M(X) := V_\delta(X)$ of size $q$, $L(X) := V_{\delta+1}(X)$, independent $M(X)$, minimum $(\delta, \delta+1)$-bridge-path length $\rho(X) = 3$, and global girth $\operatorname{girth}(X) \ge 5$.
  *(By `MINSTAR_MATCHING_AND_ASYMPTOTIC_REGIME1_ERC.md` Theorem 1, `RECTANGULAR_MINBRIDGE_FIBERS_ERC.md` Theorem 2, `GLOBAL_CONTRACTION_AND_GENERAL_WALLS_ERC.md` Theorem 1.1, and `TWO_PATH_EXCHANGE_ERC.md` Theorem 1.2, `(SK3)` unconditionally implies Unique Shortest Bridges, disjoint attachment blocks and `(RB)`, $E(K_P[W_P]) = \varnothing$, Global Contraction Theorem 1.1–1.3, Vacancy Locking Lemma B1, and fixed-vertex `(SPS)` eq. `(5)` — without requiring $\operatorname{Sym}(V)$-invariance or two-orbit support.)*

- **Symmetric Constant-Bridge-Count Kernel — `(SK3-SYM)`:** $f$ satisfies `(SK3)`, is **$\operatorname{Sym}(V)$-invariant** ($f(\sigma(X)) = f(X)$ for all $\sigma \in \operatorname{Sym}(V)$), and has constant shortest-$3$-bridge count $\mu_3(X) = \mu_3 \ge 1$ for every $X \in \operatorname{supp}(f)$.
  *(By `TWO_PATH_EXCHANGE_ERC.md` Theorem 1.2 and `GLOBAL_CONTRACTION_AND_GENERAL_WALLS_ERC.md` Theorem 3.2–3.4, `(SK3-SYM)` unconditionally implies full $S_4$-alternating symmetry `(S4-ALT)` on every bridge fiber $g_{K_P}$, the exact $\mu_3$-decomposition `(1)` below, and the Vacancy-Clique and Adjacent-Block Subdivided-$K_s$ Rigidity theorems — without requiring two-orbit support or equal-magnitude ternary coefficients.)*

- **Two-Orbit ERC Rival Pair — `(ERC)`:** $G$ is a connected $\{\delta, \delta+1\}$-bidegreed finite simple graph on $V$ ($\delta \ge 2$, $M(G) \ne \varnothing$, $L(G) \ne \varnothing$) admitting a nonisomorphic edge-deck rival $H$ ($\mathcal{ED}(H) = \mathcal{ED}(G)$), with $f := f_{G, H} = \frac{\mathbf{1}_{\mathcal{L}(G)}}{|\mathcal{L}(G)|} - \frac{\mathbf{1}_{\mathcal{L}(H)}}{|\mathcal{L}(H)|}$ and normalized ternary measure $\tilde{f} := |\mathcal{L}(G)| f \in \{-1, 0, +1\}$. By `MINPATH_PARITY_ERC.md`, `RECTANGULAR_MINBRIDGE_FIBERS_ERC.md` Theorems 1–2, `REGIME1_Q3_CLOSURE_AND_DIHEDRAL_FIBERS_ERC.md` Theorems 1–2, `GLOBAL_CONTRACTION_AND_GENERAL_WALLS_ERC.md` Theorem 3.1 (Kelly's Lemma $\mu_3(G) = \mu_3(H)$), and `TWO_PATH_EXCHANGE_ERC.md` Theorem 1.1 (eliminating all odd $\rho \ge 5$), **every `(ERC)` rival pair automatically satisfies `(SK3-SYM)` at $\rho = 3$** together with $|\mathcal{L}(G)| = |\mathcal{L}(H)|$ and ternary coefficients $\tilde{f} \in \{-1, 0, +1\}$.

### 1.2. Notation for actual bridge graphs and marked complements

Under `(SK3)`, set $k := \delta - 1 \ge 1$ and $t := q - 2 \ge k$.
- For every $X \in \operatorname{supp}(f)$, let
  $$
  J_X := \Big(M(X),\; \big\{\{u, v\} \in \binom{M(X)}{2} : \operatorname{dist}_X(u, v) = 3\big\}\Big)
  $$
  be the **actual shortest-$3$-bridge graph** on $M(X)$. By Unique Shortest Bridges (`MINSTAR_MATCHING_AND_ASYMPTOTIC_REGIME1_ERC.md` Theorem 1.2), $J_X$ is a **simple** graph whose edges correspond bijectively to the unoriented shortest $3$-bridges of $X$, so $|E(J_X)| = \mu_3(X)$. Put $b_X(u) := \deg_{J_X}(u)$ for $u \in M(X)$; call $u \in M(X)$ an **isolated minimum vertex** of $X$ if $b_X(u) = 0$.
- Define the finite nonempty family of marked bridge pairs
  $$
  \mathscr{M} := \big\{(X, P) : X \in \operatorname{supp}(f),\; P = (x_0, x_1, x_2, x_3) \text{ is a shortest } 3\text{-bridge of } X\big\}.
  $$
  For $(X, P) \in \mathscr{M}$, write $K_P := X - V(P)$, $W_P := V_\delta(K_P)$, $B_i(P) := N_X(x_i) \setminus V(P)$ ($0 \le i \le 3$, pairwise disjoint $k$-subsets of $L(X)$), $A(P) := \bigsqcup_{i=0}^3 B_i(P)$, and $T_P := M(X) \setminus \{x_0, x_3\}$ ($|T_P| = t$), so $W_P = A(P) \sqcup T_P$ with $|W_P| = 4k + t$. Write $g_{K_P}(B'_0, B'_1, B'_2, B'_3; T') := f\big(K_P + P + \bigcup_{i=0}^3 x_i B'_i\big)$ for the bridge-fiber function (and $\tilde{g}_{K_P} := |\mathcal{L}(G)| g_{K_P}$ under `(ERC)`).
- Define the **distance-$2$ graph** on $W_P$:
  $$
  C_{\mathrm{dist}}(K_P) := \Big(W_P,\; \big\{\{a, b\} \in \binom{W_P}{2} : \operatorname{dist}_{K_P}(a, b) = 2\big\}\Big),
  $$
  and the co-occurring distance-$3$ graph $\mathcal{B}_3^*(K_P) := \big(W_P,\; \{\{a, b\} : \operatorname{dist}_{K_P}(a, b) = 3 \text{ and } \exists\, Y \in \operatorname{supp}(g_{K_P}) \text{ with } a, b \in T'(Y)\}\big)$. For any $Y = (B'_0, B'_1, B'_2, B'_3; T') \in \operatorname{supp}(g_{K_P})$, put $c_j(Y) := e_{C_{\mathrm{dist}}(K_P)}(T', B'_j)$ ($0 \le j \le 3$). By `GLOBAL_CONTRACTION_AND_GENERAL_WALLS_ERC.md` Theorem 3.2 (exact decomposition at $\rho = 3$), under `(SK3-SYM)`:
  $$
  \mu_3 = 1 + c_0(Y) + c_3(Y) + e\big(\mathcal{B}_3^*(K_P)[T']\big). \tag{1}
  $$
- Define the **global minimum active boundary distance** (`GLOBAL_CONTRACTION_AND_GENERAL_WALLS_ERC.md` eq. (1)):
  $$
  D_* := \min\Big\{\operatorname{dist}_{K_P}(u, v) : (X, P) \in \mathscr{M},\; u \in A(P),\; v \in W_P \setminus \{u\},\; \operatorname{dist}_{K_P}(u, v) < \infty\Big\}. \tag{2}
  $$

---

### Theorem 1 (Bridge Intersections and Bridge-Degree Regularity)

1. **(No shared interior vertex — under `(SK3)`):** Let $f$ satisfy `(SK3)` (no $\operatorname{Sym}(V)$-invariance, common $\mu_3$, or two-orbit hypothesis needed). For every $X \in \operatorname{supp}(f)$, any two distinct shortest $3$-bridges $P, Q$ of $X$ share **no interior vertex** and cannot share both endpoints; thus $|V(P) \cap V(Q)| \le 1$, and any common vertex must be a common minimum endpoint in $M(X)$.
2. **(Uniform block-link counts and component regularity of $J_X$ — under `(SK3-SYM)`):** Let $f$ satisfy `(SK3-SYM)` (in particular, any `(ERC)` rival pair). For every $(X, P) \in \mathscr{M}$ ($P = (x_0, x_1, x_2, x_3)$), the four distance-$2$ block-link counts coincide:
   $$
   c_0(X) = c_1(X) = c_2(X) = c_3(X) =: c(X, P), \tag{3}
   $$
   and hence
   $$
   b_X(x_0) = b_X(x_3) = 1 + c(X, P). \tag{4}
   $$
   Consequently, for every $X \in \operatorname{supp}(f)$, **every connected component of the actual bridge graph $J_X$ is regular**.

---

### Theorem 2 (Complete Unconditional Exclusion of Distance-$2$ Pairs and Pairwise Vertex-Disjointness of Shortest $3$-Bridges)

Let $f$ satisfy `(SK3-SYM)` (all $\delta \ge 2$, all $q \ge \delta + 1$, arbitrary $\mu_3 \ge 1$; in particular, any `(ERC)` rival pair). Then:

1. **(Complete exclusion of $C_{\mathrm{dist}}$):** Every $(X, P) \in \mathscr{M}$ satisfies
   $$
   C_{\mathrm{dist}}(K_P) = \varnothing, \qquad\text{equivalently}\qquad \operatorname{dist}_{K_P}(a, b) \ge 3 \quad \forall\, a \ne b \in W_P. \tag{5}
   $$
   In particular, $D_* \ge 3$.
2. **(Pairwise vertex-disjointness of shortest $3$-bridges):** For every $X \in \operatorname{supp}(f)$, all $\mu_3$ shortest $3$-bridges of $X$ are **pairwise vertex-disjoint**. Equivalently, every connected component of $J_X$ is isomorphic to $K_1$ or $K_2$ ($J_X$ is a matching of size $\mu_3 \le \lfloor q / 2 \rfloor$), and for every $(X, P) \in \mathscr{M}$,
   $$
   \mu_3 = 1 + e\big(\mathcal{B}_3^*(K_P)[T_P]\big) = 1 + \big|E\big(J_X[T_P]\big)\big|, \tag{6}
   $$
   with every shortest $3$-bridge $Q \ne P$ of $X$ lying wholly inside $K_P$.

---

### Theorem 3 (Universal Metric Separations, Exclusion of Teleportation for Arbitrary $\mu_3 \ge 1$, Bridge-to-Bridge Separation $\ge D_* + 2$, and Isolated Disjoint $(3, 4)$-Path Exchanges)

Let $f$ satisfy `(SK3-SYM)` (all $\delta \ge 2$, all $q \ge \delta + 1$, arbitrary $\mu_3 \ge 1$; in particular, any `(ERC)` rival pair). Then:

1. **(Occupied-Any Separation & Bridge-Excursion Bound):** The occupied-any and occupied-vacant global minimum boundary distances coincide:
   $$
   D_* = \min\Big\{\operatorname{dist}_{K_P}(u, v) : (X, P) \in \mathscr{M},\; u \in A(P),\; v \in T_P,\; \operatorname{dist}_{K_P}(u, v) < \infty\Big\} \ge 3. \tag{7}
   $$
   In particular, for every $(X, P) \in \mathscr{M}$ and all distinct $u, v \in W_P$ with $\{u, v\} \cap A(P) \ne \varnothing$,
   $$
   \operatorname{dist}_{K_P}(u, v) \ge D_* \ge 3. \tag{8}
   $$
   Consequently, for any $(X, P) \in \mathscr{M}$ and any distinct $x_i, x_j \in V(P)$, **every simple path in $X - E(P)$ between $x_i$ and $x_j$ whose internal vertices lie outside $V(P)$ has length at least $D_* + 2$**.

2. **(Universal Exclusion of Endpoint-to-Endpoint Teleportation for Arbitrary $\mu_3 \ge 1$):** Let $(X, P) \in \mathscr{M}$, $u \in B_r(P)$, $v \in T_P$ be **any** minimizing witness achieving $\operatorname{dist}_{K_P}(u, v) = D_*$, and let $R_0 = (v, y, z_2, \dots, u)$ be **any** shortest $v$–$u$ path in $K_P$. Then every vertex of $R_0 - v = (y, z_2, \dots, u)$ is disjoint from every shortest $3$-bridge of $X$, and the replacement sets
   $$
   R_y(X, P) := \big\{t \in T_P \setminus \{v\} : \operatorname{dist}_{K_P - vy}(y, t) = 3\big\}, \qquad R_y^{\mathrm{iso}}(X, P) := \big\{t \in R_y(X, P) : b_X(t) = 0\big\}
   $$
   satisfy
   $$
   R_y(X, P) = R_y^{\mathrm{iso}}(X, P) = \{t^*\} \ne \varnothing \tag{9}
   $$
   for a unique isolated minimum vertex $t^* \in T_P \setminus \{v\}$, joined to $y$ by a **unique** length-$3$ path $Q_{\mathrm{new}} = (y, c_2, c_3, t^*)$ in $K_P - vy$.

3. **(Universal Bridge-to-Bridge Separation — All $D_* \ge 3$):** For every $X \in \operatorname{supp}(f)$ and every pair of distinct shortest $3$-bridges $P, Q$ of $X$,
   $$
   \operatorname{dist}_X\big(V(P), V(Q)\big) \ge D_* + 2. \tag{10}
   $$

4. **(Isolated Minimizing Contacts, Disjoint $(3, 4)$-Path Exchange for Arbitrary $\mu_3 \ge 1$, and Sharp Bridge Cap):**
   - **(a) Automatic isolation of every minimizing contact:** For **every** minimizing witness $(X, P, u, v)$ ($\operatorname{dist}_{K_P}(u, v) = D_*$, $u \in B_r(P)$, $v \in T_P$), the residual endpoint $v$ is **automatically an isolated minimum vertex of $X$** ($b_X(v) = 0$), and every shortest path $(x_r, u, \dots, y, v)$ of length $D_* + 1$ has all vertices outside $V(P)$ completely disjoint from every shortest $3$-bridge of $X$.
   - **(b) Isolated $9$-vertex $(3, 4)$-path exchange:** For any minimizing witness $(X, P, u, v)$ with shortest $v$–$u$ path $(v, y, \dots, u)$ in $K_P$, there exists $i_0 \in \{0, 3\}$ (unique, with $\tilde{f}(X') = -\tilde{f}(X)$, under `(ERC)`) such that $X' := X - vy + v x_{i_0} \in \operatorname{supp}(f)$. In $X'$, $P$ is destroyed, all $\mu_3 - 1$ other shortest $3$-bridges of $X$ survive intact, and the unique new shortest $3$-bridge is $Q_{\mathrm{new}} = (y, c_2, c_3, t^*) \subseteq K_P - vy$ from Part 3.2. The path $L_4 := (v, y, c_2, c_3, t^*)$ is an **induced** length-$4$ path in $X$ between two distinct isolated minimum vertices $v, t^* \in T_P$ whose vertex set $V(L_4)$ is **vertex-disjoint from and sends zero edges to** every shortest $3$-bridge of $X$ (both $P$ and every exterior bridge $Q \ne P$). Moreover, for every exterior bridge $Q \ne P$ of $X$,
     $$
     \operatorname{dist}_X\big(\{v, t^*\}, V(Q)\big) \ge D_* + 1, \qquad \operatorname{dist}_X\big(\{y, c_3\}, V(Q)\big) \ge D_*, \qquad \operatorname{dist}_X\big(c_2, V(Q)\big) \ge D_* - 1 \ge 2. \tag{11}
     $$
     In particular, setting $V_0 := V(P) \sqcup V(L_4)$ ($|V_0| = 9$) and $H_{\mathrm{ext}} := X - E(P) - E(L_4)$, $V_0$ is independent in $H_{\mathrm{ext}}$, $d_{H_{\mathrm{ext}}}(w) = k = \delta - 1$ for every $w \in V_0$, and all $\mu_3 - 1$ exterior shortest $3$-bridges of $X$ lie intact inside $H_{\mathrm{ext}} - V_0$.
   - **(c) Sharp bridge cap and immediate new unconditional ERC closures:** Every $X \in \operatorname{supp}(f)$ has at least two isolated minimum vertices, giving
     $$
     \mu_3 \le \left\lfloor \frac{q - 2}{2} \right\rfloor. \tag{12}
     $$
     Consequently, **every connected $\{\delta, \delta+1\}$-bidegreed finite simple graph $G$ ($\delta \ge 2$) with $q = 4$, and every connected $\{2, 3\}$- or $\{3, 4\}$-bidegreed finite simple graph $G$ with $q = 5$, is unconditionally edge-reconstructible for all $\rho(G) \ge 3$ and all $\mu_\rho(G) \ge 1$**.

---

## 2. Complete Computer-Free Proofs

### Step 1. Proof of Theorem 1 (Bridge Intersections and Bridge-Degree Regularity)

#### 1.1. Proof of Part 1 (No shared interior vertex under `(SK3)`)
Assume $f$ satisfies `(SK3)`. Let $P = (x_0, x_1, x_2, x_3)$ and $Q = (y_0, y_1, y_2, y_3)$ be two distinct shortest $3$-bridges of $X \in \operatorname{supp}(f)$. Here $V(P) \cap M(X) = \{x_0, x_3\}$, $V(P) \cap L(X) = \{x_1, x_2\}$, $V(Q) \cap M(X) = \{y_0, y_3\}$, and $V(Q) \cap L(X) = \{y_1, y_2\}$.

1. **Cannot share both endpoints:** By Unique Shortest Bridges (`MINSTAR_MATCHING_AND_ASYMPTOTIC_REGIME1_ERC.md` Theorem 1.2, which holds under `(SK3)` without $\operatorname{Sym}(V)$-invariance), there is at most one shortest $3$-bridge between any pair of vertices of $M(X)$; hence $\{x_0, x_3\} \ne \{y_0, y_3\}$ since $P \ne Q$.
2. **Cannot share an interior vertex:** Suppose for contradiction that $P$ and $Q$ share an interior vertex $a \in \{x_1, x_2\} \cap \{y_1, y_2\} \subseteq L(X)$. Reversing $P$ and/or $Q$ if necessary, assume $a = x_1 = y_1$, so
   $$
   P = (x_0, a, x_2, x_3), \qquad Q = (y_0, a, y_2, y_3).
   $$
   Check every possible coincidence among $\{x_0, y_0, a, x_2, y_2, x_3, y_3\}$:
   - **$y_0 = x_0$:** Both $x_0, y_0 \in M(X)$ are adjacent to $a \in L(X)$. If $y_0 \ne x_0$, then $(x_0, a, y_0)$ is a simple path of length $2 < 3$ in $X$ between distinct vertices of $M(X)$, contradicting $\rho(X) = 3$. Hence $y_0 = x_0$.
   - **$y_3 \ne x_3$:** Since $y_0 = x_0$ and $\{x_0, x_3\} \ne \{y_0, y_3\}$, necessarily $y_3 \ne x_3$.
   - **$y_2 \ne x_2$:** If $y_2 = x_2$, then $x_2 \in L(X)$ is adjacent to both $x_3 \in M(X)$ and $y_3 \in M(X)$ with $y_3 \ne x_3$, giving the length-$2$ path $(x_3, x_2, y_3)$ between distinct vertices of $M(X)$, contradicting $\rho(X) = 3$. *(Note also that if $y_3 = x_3$ while $y_2 \ne x_2$, then $(a, x_2, x_3, y_2, a)$ is a $4$-cycle in $X$, independently contradicting $\operatorname{girth}(X) \ge 5$.)*
   - Since $\{x_0, x_3, y_3\} \subseteq M(X)$ is disjoint from $\{a, x_2, y_2\} \subseteq L(X)$, and each of $P$ and $Q$ is a simple path, the six vertices $x_0, a, x_2, x_3, y_2, y_3$ are **pairwise distinct**; in particular $y_2, y_3 \notin V(P)$.

   Now apply fixed-vertex Short-Path Interior Surgery (`TWO_PATH_EXCHANGE_ERC.md` Theorem 1.2, eq. `(5)`, valid under `(SK3)` without $\operatorname{Sym}(V)$-invariance) to swap $x_0$ and $a$ along $P$:
   $$
   X' := (X - E(P)) + (a, x_0, x_2, x_3) \in \operatorname{supp}(f) \qquad \big(f(X') = -f(X) \ne 0\big).
   $$
   In $X'$, $d_{X'}(a) = d_X(a) - 1 = \delta$ and $d_{X'}(y_3) = d_X(y_3) = \delta$ (since $y_3 \notin V(P)$), so $a, y_3 \in M(X')$ are distinct minimum vertices. Because $y_2, y_3 \notin V(P)$, neither edge $a y_2$ nor $y_2 y_3$ belongs to $E(P)$, so both survive intact in $X'$. Hence $(a, y_2, y_3)$ is a simple path of length $2 < 3$ in $X'$ between distinct minimum vertices, contradicting $\rho(X') = 3$.

Since $M(X) \cap L(X) = \varnothing$, any vertex in $V(P) \cap V(Q)$ must lie in $M(X)$, and by step 1 at most one such vertex can be shared.

#### 1.2. Proof of Part 2 (Uniform link counts and component regularity under `(SK3-SYM)`)
Assume $f$ satisfies `(SK3-SYM)`. Fix any $(X, P) \in \mathscr{M}$ with $P = (x_0, x_1, x_2, x_3)$, $K := K_P$, $B_i := B_i(P)$, and $T := T_P$.

1. **Exact identification of $b_X(x_0)$ and $b_X(x_3)$:** In the proof of `GLOBAL_CONTRACTION_AND_GENERAL_WALLS_ERC.md` Theorem 3.2 (exact decomposition `(1)` at $\rho = 3$, valid under `(SK3-SYM)`), the shortest $3$-bridges of any $Y = (B'_0, B'_1, B'_2, B'_3; T') \in \operatorname{supp}(g_K)$ partition into four disjoint classes:
   - $P$ itself (the unique shortest $3$-bridge between $x_0$ and $x_3$);
   - shortest $3$-bridges between $x_0$ and $T'$, each of the form $(x_0, a, z, t)$ with $a \in B'_0, t \in T', at \in E(C_{\mathrm{dist}}(K))$, in exact bijection with edges of $C_{\mathrm{dist}}(K)$ between $T'$ and $B'_0$ (count $c_0(Y)$, with $|N_{C_{\mathrm{dist}}(K)}(t) \cap B'_0| \le 1$ for every $t \in T'$ by Unique Shortest Bridges);
   - symmetrically, shortest $3$-bridges between $x_3$ and $T'$ (exact count $c_3(Y)$);
   - shortest $3$-bridges with both endpoints in $T'$, all of which lie wholly inside $K$ (since entering and exiting $V(P)$ costs $\ge 2 + 2 = 4 > 3$ edges by $E(K[W_P]) = \varnothing$) and correspond bijectively to $E(\mathcal{B}_3^*(K)[T']) = E(J_Y[T'])$.

   In particular, for every $Y \in \operatorname{supp}(g_K)$,
   $$
   b_Y(x_0) = 1 + c_0(Y), \qquad b_Y(x_3) = 1 + c_3(Y), \qquad\text{and}\qquad J_Y[T'] = \mathcal{B}_3^*(K)[T'] \text{ depends only on } (K, T'). \tag{13}
   $$

2. **Proof of (3) and (4):** By `(S4-ALT)` (`TWO_PATH_EXCHANGE_ERC.md` Theorem 1.2), for every $\sigma \in S_4$, the graph $Y_\sigma := (B_{\sigma(0)}, B_{\sigma(1)}, B_{\sigma(2)}, B_{\sigma(3)}; T)$ belongs to $\operatorname{supp}(g_K)$ with the exact same complement $K$ and residual set $T$, hence the exact same $e(\mathcal{B}_3^*(K)[T])$. Applying `(1)` to $Y_\sigma$ gives, for every unordered pair $\{i, j\} \in \binom{\{0, 1, 2, 3\}}{2}$ (choosing $\sigma \in S_4$ with $\{\sigma(0), \sigma(3)\} = \{i, j\}$):
   $$
   c_i(X) + c_j(X) = \mu_3 - 1 - e\big(\mathcal{B}_3^*(K)[T]\big) =: S_X,
   $$
   independent of $\{i, j\}$. For any distinct $i, j \in \{0, 1, 2, 3\}$, choose $r \in \{0, 1, 2, 3\} \setminus \{i, j\}$; subtracting $c_j(X) + c_r(X) = S_X$ from $c_i(X) + c_r(X) = S_X$ yields $c_i(X) = c_j(X)$. Setting $c(X, P) := c_0(X)$ gives (3), and substituting into (13) gives (4): $b_X(x_0) = b_X(x_3) = 1 + c(X, P)$.

3. **Component regularity of $J_X$:** Because (4) holds for **every** shortest $3$-bridge $P = (x_0, x_1, x_2, x_3)$ of $X$ — i.e., for every edge $x_0 x_3 \in E(J_X)$ — adjacent vertices of $J_X$ have equal degree in $J_X$. Hence every connected component of $J_X$ is regular. $\square$

---

### Step 2. Proof of Theorem 2 (Complete Exclusion of $C_{\mathrm{dist}}(K_P)$)

Assume $f$ satisfies `(SK3-SYM)`. Fix any $(X, P) \in \mathscr{M}$ with $P = (x_0, x_1, x_2, x_3)$, $K := K_P$, $W := W_P$, $B_i := B_i(P)$, $T := T_P$, $A := C_{\mathrm{dist}}(K)$, and $c := c(X, P) = c_0(X) = c_1(X) = c_2(X) = c_3(X)$ (Theorem 1.2). Set $J := J_X[T] = \mathcal{B}_3^*(K)[T]$. By (13), for every $\sigma \in S_4$ the supported graph $Y_\sigma := (B_{\sigma(0)}, B_{\sigma(1)}, B_{\sigma(2)}, B_{\sigma(3)}; T) \in \operatorname{supp}(g_K)$ satisfies $J_{Y_\sigma}[T] = J$ and $b_{Y_\sigma}(x_0) = b_{Y_\sigma}(x_3) = 1 + c$.

For each $t \in T$, define its **link set**
$$
I(t) := \big\{i \in \{0, 1, 2, 3\} : N_A(t) \cap B_i \ne \varnothing\big\}.
$$
By Unique Shortest Bridges (equivalently Vacancy Locking Lemma B1, `GLOBAL_CONTRACTION_AND_GENERAL_WALLS_ERC.md` Theorem 2.1), $|N_A(t) \cap B_i| \le 1$ for every $t \in T$ and $i \in \{0, 1, 2, 3\}$, so
$$
c = c_i(X) = e_A(T, B_i) = \big|\{t \in T : i \in I(t)\}\big| \qquad \forall\, i \in \{0, 1, 2, 3\}. \tag{14}
$$
Moreover, for any $\sigma \in S_4$ with endpoint block pair $E := \{\sigma(0), \sigma(3)\} \in \binom{\{0, 1, 2, 3\}}{2}$, the neighbors of $t \in T$ in $J_{Y_\sigma}$ consist of $N_J(t)$, together with $x_0$ iff $\sigma(0) \in I(t)$, and $x_3$ iff $\sigma(3) \in I(t)$; hence
$$
b_{Y_\sigma}(t) = \deg_J(t) + |I(t) \cap E| \qquad \forall\, t \in T. \tag{15}
$$

#### Step 2.1. The 1-or-4 link-set dichotomy
We claim that for every $t \in T$ with $I(t) \ne \varnothing$,
$$
|I(t)| \in \{1, 4\}, \qquad\text{with}\qquad \deg_J(t) = \begin{cases} c & \text{if } |I(t)| = 1, \\ c - 1 & \text{if } |I(t)| = 4. \end{cases} \tag{16}
$$
*Proof.* Pick $i \in I(t)$. For **every** $j \in \{0, 1, 2, 3\} \setminus \{i\}$, choose $\sigma \in S_4$ with $\sigma(0) = i$ and $\sigma(3) = j$. In $Y_\sigma \in \operatorname{supp}(g_K)$, $t$ is adjacent to $x_0$ in $J_{Y_\sigma}$ (as $i \in I(t)$), so $t$ and $x_0$ lie in the same connected component of $J_{Y_\sigma}$. By Theorem 1.2 (component regularity of $J_{Y_\sigma}$) and (15),
$$
\deg_J(t) + 1 + \mathbf{1}_{\{j \in I(t)\}} = b_{Y_\sigma}(t) = b_{Y_\sigma}(x_0) = 1 + c \quad \Longrightarrow \quad \mathbf{1}_{\{j \in I(t)\}} = c - \deg_J(t).
$$
Because $c - \deg_J(t)$ is independent of $j \in \{0, 1, 2, 3\} \setminus \{i\}$, either $c - \deg_J(t) = 0$ (forcing $j \notin I(t)$ for all $j \ne i$, so $I(t) = \{i\}$ and $\deg_J(t) = c$) or $c - \deg_J(t) = 1$ (forcing $j \in I(t)$ for all $j \ne i$, so $I(t) = \{0, 1, 2, 3\}$ and $\deg_J(t) = c - 1$). $\square$

#### Step 2.2. Elimination of $|I(t)| = 4$ (the $x_1 x_3$ trick)
Suppose for contradiction that some $t \in T$ satisfies $I(t) = \{0, 1, 2, 3\}$. For each $i \in \{0, 1, 2, 3\}$, let $a_i \in N_A(t) \cap B_i$ and let $z_i \in V(K) \setminus W$ be a common neighbor of $t$ and $a_i$ in $K$ (note $z_i \notin W$ by $E(K[W]) = \varnothing$).

1. **Switching the marked bridge to $Q := (x_0, a_0, z_0, t)$:** Because $x_0, t \in M(X)$ are distinct, $a_0 \in B_0 \subset L(X)$, and $z_0 \in V(K) \setminus W \subset L(X)$, $Q$ is a shortest $3$-bridge of $X$, so $(X, Q) \in \mathscr{M}$. Write $K' := X - V(Q)$, $W' := V_\delta(K')$, $A' := C_{\mathrm{dist}}(K')$, and let the attachment blocks and residual set of $Q = (x_0, a_0, z_0, t)$ be
   $$
   B'_0 := N_X(x_0) \setminus V(Q),\quad B'_1 := N_X(a_0) \setminus V(Q),\quad B'_2 := N_X(z_0) \setminus V(Q),\quad B'_3 := N_X(t) \setminus V(Q),\quad T' := M(X) \setminus \{x_0, t\}.
   $$
   Verify the two links of $x_3 \in T'$ in $K'$:
   - *$x_1 \in B'_0$ and $0 \in I'(x_3)$:* Since $V(Q) \cap V(P) = \{x_0\}$, we have $x_1 \in N_X(x_0) \setminus V(Q) = B'_0$, $x_2 \in V(K')$, and $x_3 \in M(X) \setminus \{x_0, t\} = T'$. Thus $(x_1, x_2, x_3)$ is a length-$2$ path in $K'$ between $x_1 \in B'_0 \subset W'$ and $x_3 \in T' \subset W'$; since $E(K'[W']) = \varnothing$, $\operatorname{dist}_{K'}(x_1, x_3) = 2$, so $x_1 \in N_{A'}(x_3) \cap B'_0$ and **$0 \in I'(x_3)$**.
   - *$z_3 \in B'_3$ and $3 \in I'(x_3)$:* In $X$, both $Q = (x_0, a_0, z_0, t)$ and $Q_3 := (x_3, a_3, z_3, t)$ are distinct shortest $3$-bridges (as $x_3 \ne x_0$). By Theorem 1.1 (no shared interior vertex), **$z_3 \ne z_0$**; since $z_3 \in V(K) \setminus W$ is also disjoint from $\{x_0, a_0, t\}$, we have $z_3 \in N_X(t) \setminus V(Q) = B'_3$. Likewise $a_3 \in B_3$ is disjoint from $V(Q) = \{x_0, a_0, z_0, t\}$ (since $B_3$ is disjoint from $V(P), B_0, V(K) \setminus W, T$), so $(x_3, a_3, z_3)$ is a length-$2$ path in $K'$ between $x_3 \in T' \subset W'$ and $z_3 \in B'_3 \subset W'$. Since $E(K'[W']) = \varnothing$, $\operatorname{dist}_{K'}(x_3, z_3) = 2$, so $z_3 \in N_{A'}(x_3) \cap B'_3$ and **$3 \in I'(x_3)$**.

2. **Forcing $w \in B'_1$ and two length-$2$ paths through $w$ in $K$:** Since $\{0, 3\} \subseteq I'(x_3)$, Step 2.1 applied to $(X, Q) \in \mathscr{M}$ forces $I'(x_3) = \{0, 1, 2, 3\}$. In particular $1 \in I'(x_3)$, so there exists $w \in N_{A'}(x_3) \cap B'_1$. By the Vacancy-Clique Theorem (`GLOBAL_CONTRACTION_AND_GENERAL_WALLS_ERC.md` Theorem 3.3, valid under `(SK3-SYM)`) applied to $A' = C_{\mathrm{dist}}(K')$, the connected component of $A'$ containing $x_3$ is a clique containing $\{x_3, x_1, w\}$, giving
   $$
   \operatorname{dist}_{K'}(x_3, w) = 2 \qquad\text{and}\qquad \operatorname{dist}_{K'}(x_1, w) = 2.
   $$
   Let $b_3 \in N_{K'}(x_3) \cap N_{K'}(w)$ and $b_1 \in N_{K'}(x_1) \cap N_{K'}(w)$.
   - *Check $w \in V(K) \setminus W$ and $w x_2 \notin E(X)$:* Because $a_0 \in B_0$ has unique neighbor $x_0$ in $V(P)$ (as $B_0, B_1, B_2, B_3$ are pairwise disjoint) and $x_0 \in V(Q)$, the set $B'_1 = N_X(a_0) \setminus V(Q)$ is disjoint from $V(P)$; hence $w \in V(K)$. Since $a_0 \in B_0 \subset W$ and $a_0 w \in E(K)$, $E(K[W]) = \varnothing$ forces $w \notin W$. In particular $w \notin B_2 = N_X(x_2) \setminus V(P)$, so **$w x_2 \notin E(X)$**!
   - *Identify $b_1 \in B_1$ and $b_3 \in B_3$:* Since $N_{K'}(x_1) = (N_X(x_1) \setminus V(Q)) = \{x_2\} \sqcup B_1$ and $N_{K'}(x_3) = (N_X(x_3) \setminus V(Q)) = \{x_2\} \sqcup B_3$, excluding $x_2$ immediately forces **$b_1 \in B_1$** and **$b_3 \in B_3$**!
   - Thus $a_0 w, w b_1, w b_3 \in E(K)$, giving length-$2$ paths $(a_0, w, b_1)$ and $(a_0, w, b_3)$ in $K$ (hence $a_0 b_1, a_0 b_3 \in E(A)$).

3. **Contradiction:** Because $a_0 \in C$ (the component of $A = C_{\mathrm{dist}}(K)$ containing $t$ and $a_0$) and $a_0 b_1, a_0 b_3 \in E(A)$, both $b_1$ and $b_3$ belong to $C$ (in fact $b_1 = a_1$ and $b_3 = a_3$, contradicting Adjacent-Block Subdivided-$K_5$ Rigidity, `GLOBAL_CONTRACTION_AND_GENERAL_WALLS_ERC.md` Theorem 3.4, since the pairs $\{a_0, a_1\}$ and $\{a_0, a_3\}$ share the middle vertex $w$). Directly via Theorem 1.1: by Vacancy Locking Lemma B1 (`GLOBAL_CONTRACTION_AND_GENERAL_WALLS_ERC.md` Theorem 2.1) applied to $C$ at $X$, swapping $a_0 \leftrightarrow t$ leaves $B_1$ and $B_3$ untouched and produces $X_1 := (a_0\; t) \cdot X \in \operatorname{supp}(g_K)$ with $a_0 \in T(X_1)$, $b_1 \in B_1(X_1)$, and $b_3 \in B_3(X_1)$. Applying `(S4-ALT)` to move $(B_1, B_3)$ to endpoint slots $(0, 3)$ yields $X_2 \in \operatorname{supp}(g_K)$ with $a_0 \in T(X_2) \subset M(X_2)$, $b_1 \in B_0(X_2)$, and $b_3 \in B_3(X_2)$. Then $(a_0, w, b_1, x_0)$ and $(a_0, w, b_3, x_3)$ are two distinct shortest $3$-bridges of $X_2$ (all six vertices $a_0, w, b_1, x_0, b_3, x_3$ lie in the pairwise disjoint sets $T(X_2)$, $V(K) \setminus W$, $B_0(X_2)$, $\{x_0\}$, $B_3(X_2)$, $\{x_3\}$) sharing the interior vertex $w$, contradicting Theorem 1.1!

Hence $|I(t)| \in \{0, 1\}$ for **every** $t \in T$.

#### Step 2.3. Elimination of $|I(t)| = 1$ (singleton-link capacity contradiction)
Suppose for contradiction that $c > 0$. For each $i \in \{0, 1, 2, 3\}$, put $T_i := \{t \in T : I(t) = \{i\}\}$. Because $|I(t)| \le 1$ for every $t \in T$, the sets $T_0, T_1, T_2, T_3$ are pairwise disjoint and (14) gives
$$
|T_i| = c > 0 \qquad \forall\, i \in \{0, 1, 2, 3\}.
$$
Pick $t \in T_0$ (so $I(t) = \{0\}$). By (16), $\deg_J(t) = c$. Let $s \in N_J(t) \subseteq T \setminus \{t\}$ be **any** neighbor of $t$ in the simple graph $J$. For every $E = \{i, j\} \in \binom{\{0, 1, 2, 3\}}{2}$, choosing $\sigma \in S_4$ with $\{\sigma(0), \sigma(3)\} = E$, the edge $ts \in E(J) = E(J_{Y_\sigma}[T])$ places $t$ and $s$ in the same connected component of $J_{Y_\sigma}$. By Theorem 1.2 and (15),
$$
\deg_J(t) + |I(t) \cap E| = b_{Y_\sigma}(t) = b_{Y_\sigma}(s) = \deg_J(s) + |I(s) \cap E| \qquad \forall\, E \in \binom{\{0, 1, 2, 3\}}{2}.
$$
Setting $d_r := \mathbf{1}_{\{r \in I(t)\}} - \mathbf{1}_{\{r \in I(s)\}}$ ($0 \le r \le 3$), we have $d_i + d_j = \deg_J(s) - \deg_J(t)$ for all $0 \le i < j \le 3$. Comparing $d_i + d_r$ and $d_j + d_r$ (for $r \notin \{i, j\}$) yields $d_0 = d_1 = d_2 = d_3 =: \kappa \in \{-1, 0, +1\}$. Since $\mathbf{1}_{\{r \in I(t)\}} = (1, 0, 0, 0)$, the vector $\mathbf{1}_{\{r \in I(s)\}} = (1 - \kappa, -\kappa, -\kappa, -\kappa)$ lies in $\{0, 1\}^4$, which forces $\kappa = 0$ (as $\kappa = 1 \implies -\kappa = -1$ and $\kappa = -1 \implies 1 - \kappa = 2$). Therefore $I(s) = \{0\}$, i.e., $s \in T_0 \setminus \{t\}$.

Because this holds for every $s \in N_J(t)$, we obtain $N_J(t) \subseteq T_0 \setminus \{t\}$ and hence
$$
c = \deg_J(t) = |N_J(t)| \le |T_0 \setminus \{t\}| = c - 1,
$$
a contradiction! Therefore **$c = 0$**, i.e., $C_{\mathrm{dist}}(K_P)$ has **no edge between $T_P$ and $A(P)$**, for **every** $(X, P) \in \mathscr{M}$.

#### Step 2.4. Elimination of remaining edges of $C_{\mathrm{dist}}(K_P)$ and Proof of Parts 1 & 2
Fix any $(X, P) \in \mathscr{M}$ and any edge $ab \in E(C_{\mathrm{dist}}(K_P))$:
- Cannot have $a, b \in T_P$, since $T_P \subseteq M(X)$ and $\operatorname{dist}_X(a, b) \le \operatorname{dist}_{K_P}(a, b) = 2 < 3 = \rho(X)$.
- Cannot have one of $a, b$ in $T_P$ and the other in $A(P)$, by Step 2.3 ($c(X, P) = 0$).
- Cannot have both $a, b \in A(P)$: say $a \in B_i(P)$ and $b \in B_j(P)$ (explicitly allowing $i = j$ when $k = \delta - 1 \ge 2$). Applying Rectangular Bridge-Fiber Annihilation `(RB)` (`RECTANGULAR_MINBRIDGE_FIBERS_ERC.md` Theorem 2) at role $i$ with $B_i^- := B_i(P) \setminus \{a\}$ gives
  $$
  \sum_{w \in \{a\} \sqcup T_P} g_{K_P}\big(\dots, B_i^- \cup \{w\}, \dots;\; (T_P \cup \{a\}) \setminus \{w\}\big) = 0.
  $$
  Because the $w = a$ term is $f(X) \ne 0$, some $w_1 \in T_P$ yields a supported graph $Y := X - x_i a + x_i w_1 \in \operatorname{supp}(g_{K_P}) \subseteq \operatorname{supp}(f)$. Then $(Y, P) \in \mathscr{M}$ has the **exact same** complement $K_P$ (hence the exact same $C_{\mathrm{dist}}(K_P)$), with $a \in T_P(Y)$ and $b \in B_j(Y) \subseteq A(P; Y)$ (since $b \ne a$, $b$ stays in $B_j$ if $j \ne i$ and stays in $B_i^- \subset B_i(Y)$ if $j = i$). Thus $ab$ is a $T_P(Y)$–$A(P; Y)$ edge of $C_{\mathrm{dist}}(K_P)$ in $(Y, P)$, contradicting Step 2.3!

Therefore $C_{\mathrm{dist}}(K_P) = \varnothing$ for every $(X, P) \in \mathscr{M}$. Combined with $E(K_P[W_P]) = \varnothing$, this gives $\operatorname{dist}_{K_P}(a, b) \ge 3$ for all distinct $a, b \in W_P$ (hence $D_* \ge 3$), proving Part 1.

For Part 2: for any $X \in \operatorname{supp}(f)$ and any shortest $3$-bridge $P = (x_0, x_1, x_2, x_3)$ of $X$, Step 2.3 gives $c(X, P) = 0$, so Theorem 1.2 eq. `(4)` yields $b_X(x_0) = b_X(x_3) = 1$. Thus every vertex of $M(X)$ has degree $0$ or $1$ in $J_X$ (every component of $J_X$ is $K_1$ or $K_2$, so $J_X$ is a matching of size $\mu_3 \le \lfloor q / 2 \rfloor$). Combined with Theorem 1.1 (no shared interior vertex), **all $\mu_3$ shortest $3$-bridges of $X$ are pairwise vertex-disjoint**. Substituting $c_0(X) = c_3(X) = 0$ into `(1)` and `(13)` immediately gives `(6)`, and every shortest $3$-bridge $Q \ne P$ of $X$ lies wholly inside $K_P$ (as proved in Step 1.2). $\square$

---

### Step 3. Proof of Theorem 3 (Universal Metric Separations, Arbitrary-$\mu_3$ No-Teleportation, and Bridge-to-Bridge Separation)

Assume $f$ satisfies `(SK3-SYM)`. The proof proceeds in strict acyclic order: Part 3.1 $\to$ Preliminary Bridge Separation $\ge D_* + 1$ $\to$ Part 3.2 ($R_y^{\mathrm{iso}} \ne \varnothing$) $\to$ Part 3.3 ($\ge D_* + 2$ for all $D_* \ge 3$) $\to$ Part 3.4.

#### 3.1. Proof of Part 1 (Occupied-Any Separation & Bridge-Excursion Bound)
By `GLOBAL_CONTRACTION_AND_GENERAL_WALLS_ERC.md` Theorem 1.1–1.2, $D_* < \infty$ and the minimum in `(2)` is attained by some $(X, P) \in \mathscr{M}$ with $u \in A(P)$ and $v \in T_P$ (if a minimizing pair has both $u, v \in A(P)$, applying `(RB)` to release $v$ into $T_P$ while keeping $u$ attached — even if $u, v$ lie in the same block $B_i$ when $k \ge 2$ — preserves $K_P$ and realizes the same distance $D_*$ with $v \in T_P$). Combined with Theorem 2.1 ($D_* \ge 3$), this establishes `(7)` and `(8)`.

For the bridge-excursion bound: let $(X, P) \in \mathscr{M}$, let $x_i, x_j \in V(P)$ be distinct, and let $\Gamma$ be a simple path in $X - E(P)$ from $x_i$ to $x_j$ whose internal vertices lie outside $V(P)$.
- Because $P$ is induced in $X$ (`RECTANGULAR_MINBRIDGE_FIBERS_ERC.md` Theorem 2), $x_i x_j \notin E(X - E(P))$, so $|E(\Gamma)| \ge 2$.
- If $|E(\Gamma)| = 2$, say $\Gamma = (x_i, w, x_j)$, then $w \in B_i(P) \cap B_j(P)$, contradicting pairwise disjointness of $B_0(P), \dots, B_3(P)$.
- Hence $|E(\Gamma)| \ge 3$, so $\Gamma = (x_i, u, \dots, v, x_j)$ with $u \in B_i(P)$, $v \in B_j(P)$ ($u \ne v$ as $B_i(P) \cap B_j(P) = \varnothing$), and the subpath $(u, \dots, v)$ lies wholly inside $K_P$. By `(8)`, $|E(\Gamma)| = 2 + |E(u \to v)| \ge 2 + \operatorname{dist}_{K_P}(u, v) \ge D_* + 2$.

#### 3.2. Preliminary Bridge-to-Bridge Lemma ($\operatorname{dist}_X(V(P), V(Q)) \ge D_* + 1$ for all $D_* \ge 3$)
**Lemma 3.A.** *For every $X \in \operatorname{supp}(f)$ and every pair of distinct shortest $3$-bridges $P, Q$ of $X$,*
$$
\operatorname{dist}_X\big(V(P), V(Q)\big) \ge D_* + 1. \tag{17}
$$
*Proof.* By Theorem 2.2, $V(P) \cap V(Q) = \varnothing$, so $L := \operatorname{dist}_X(V(P), V(Q)) \ge 1$. Let $R = (p_*, w_1, \dots, w_{L - 1}, q_*)$ be a shortest path in $X$ from $p_* \in V(P)$ to $q_* \in V(Q)$; by minimality of $L$, all internal vertices $w_1, \dots, w_{L - 1}$ lie outside $V(P) \cup V(Q)$. Apply fixed-vertex `(SPS)` (`TWO_PATH_EXCHANGE_ERC.md` Theorem 1.2 eq. `(5)`) to $Q$ to obtain a supported graph $X_1 := (X - E(Q)) + Q_1 \in \operatorname{supp}(f)$, where $Q_1$ is a shortest $3$-bridge on $V(Q)$ having **$q_*$ as an endpoint**.
- Because $V(P) \cap V(Q) = \varnothing$, every edge incident to $V(P)$ avoids $E(Q)$ and every vertex of $V(P)$ keeps its exact degree from $X$; hence $P$ remains a shortest $3$-bridge of $X_1$ with $B_i(P; X_1) = B_i(P; X)$, while $q_* \in M(X_1) \setminus V(P) = T_P(X_1)$.
- If $L = 1$, then $p_* q_* \in E(X_1)$ with $p_* \in V(P)$ and $q_* \in T_P(X_1)$, contradicting $T_P(X_1) \cap N_{X_1}(V(P)) = \varnothing$ (as $B_i(P; X_1) \subseteq L(X_1)$ while $T_P(X_1) \subseteq M(X_1)$).
- Hence $L \ge 2$, so $w_1 \in B_r(P; X_1) \subseteq A(P; X_1)$ (where $p_* = x_r$). Because none of $w_1, \dots, w_{L - 1}$ belongs to $V(P) \cup V(Q)$, every edge of the subpath $(w_1, \dots, w_{L - 1}, q_*)$ avoids $E(Q)$ and $V(P)$, so $(w_1, \dots, w_{L - 1}, q_*) \subseteq K_P(X_1)$. By `(8)`, $L - 1 \ge \operatorname{dist}_{K_P(X_1)}(w_1, q_*) \ge D_*$, proving `(17)`. $\square$

#### 3.3. Proof of Part 2 (Universal No-Endpoint-to-Endpoint Teleportation for Arbitrary $\mu_3 \ge 1$)
Let $(X, P) \in \mathscr{M}$, $u \in B_r(P)$, $v \in T_P$ satisfy $\operatorname{dist}_{K_P}(u, v) = D_*$, and let $R_0 = (v = z_0, y = z_1, z_2, \dots, z_{D_*} = u)$ be any shortest $v$–$u$ path in $K := K_P$. Put $W := W_P$, $T := T_P$, $B_j := B_j(P)$, and
$$
A_y := \big\{w \in W \setminus \{v\} : \operatorname{dist}_{K - vy}(y, w) = 2\big\}.
$$

1. **Every vertex of $R_0 - v$ avoids all shortest $3$-bridges of $X$:** Clearly $R_0 \subseteq K$ avoids $V(P)$. If some $z_j$ ($1 \le j \le D_*$) belonged to $V(Q)$ for a shortest $3$-bridge $Q \ne P$ of $X$, then $(x_r, u = z_{D_*}, z_{D_* - 1}, \dots, z_j)$ would be a path in $X$ from $V(P)$ to $V(Q)$ of length $1 + (D_* - j) \le D_*$, contradicting Lemma 3.A eq. `(17)`. In particular, **$y$ does not lie on any shortest $3$-bridge of $X$**.

2. **Bridge count under contraction switches along $vy$:** By `(S4-ALT)`, for every $\sigma \in S_4$ the graph $X_\sigma := (B_{\sigma(0)}, B_{\sigma(1)}, B_{\sigma(2)}, B_{\sigma(3)}; T)$ lies in $\operatorname{supp}(g_K)$, has the exact same complement $K$, residual set $T$, vertices $u, v, y$, edge $vy$, sets $A_y, R_y, R_y^{\mathrm{iso}}$, and (by `(13)` and Theorem 2.2) the exact same $\mu_3 - 1$ exterior shortest $3$-bridges inside $K$ (all avoiding $y$). Moreover, $(X_\sigma, P, u, v)$ remains a minimizing witness for $D_*$ with first edge $vy$.
   By Global Contraction (`GLOBAL_CONTRACTION_AND_GENERAL_WALLS_ERC.md` Theorem 1.3, valid under `(SK3)` without ternarity), for each $\sigma \in S_4$ the deficient card $Z_\sigma := X_\sigma - vy$ satisfies $f(X_\sigma) + f(Z_\sigma + v x_0) + f(Z_\sigma + v x_3) = 0$, so there exists at least one $i \in \{0, 3\}$ such that
   $$
   X'_\sigma := X_\sigma - vy + v x_i \in \operatorname{supp}(f).
   $$
   In any such $X'_\sigma$, $M(X'_\sigma) = (M(X_\sigma) \setminus \{x_i\}) \sqcup \{y\}$ and $L(X'_\sigma) = (L(X_\sigma) \setminus \{y\}) \sqcup \{x_i\}$:
   - $P$ is destroyed (as $x_i \in L(X'_\sigma)$).
   - Every exterior shortest $3$-bridge $Q \ne P$ of $X_\sigma$ (including a bridge incident to $v$, if $b_X(v) = 1$) **survives intact** in $X'_\sigma$: $y \notin V(Q)$, $x_i \notin V(Q)$, $d_{X'_\sigma}(v) = \delta - 1 + 1 = \delta$, and all other degrees and edges of $Q$ are unchanged!
   - By constant $\mu_3(X'_\sigma) = \mu_3$, $X'_\sigma$ has **exactly one new shortest $3$-bridge $Q_\sigma$**!

3. **Classification of the unique new shortest $3$-bridge $Q_\sigma$:**
   - **$x_i \notin V(Q_\sigma)$ (hence $Q_\sigma \subseteq X_\sigma - vy$):**
     - If $Q_\sigma$ used $v x_i$, then since $v \in M(X'_\sigma)$, $Q_\sigma = (v, x_i, s, m)$ with $x_i s, sm \in E(X_\sigma - vy)$ and $m \in M(X'_\sigma) \setminus \{v\} = (M(X_\sigma) \setminus \{x_i, v\}) \sqcup \{y\}$. If $m \in M(X_\sigma) \setminus \{x_i, v\}$, then $(x_i, s, m)$ is a length-$2$ path in $X_\sigma$ between distinct vertices of $M(X_\sigma)$, contradicting $\rho(X_\sigma) = 3$. If $m = y$, then $(x_i, s, y, v)$ is a simple length-$3$ path in $X_\sigma$ between distinct minimum vertices $x_i, v \in M(X_\sigma)$ (note $s \ne v$ by simplicity of $Q_\sigma$), hence a shortest $3$-bridge of $X_\sigma$ distinct from $P$ yet sharing endpoint $x_i$ with $P$, contradicting Theorem 2.2!
     - If $x_i \in V(Q_\sigma)$ without using $v x_i$, then $x_i \in L(X'_\sigma)$ is an interior vertex of $Q_\sigma$, hence adjacent to some endpoint $m' \in M(X'_\sigma) \setminus \{v\}$ of $Q_\sigma$; then $(v, x_i, m')$ is a length-$2$ path between distinct minimum vertices of $X'_\sigma$, contradicting $\rho(X'_\sigma) = 3$.
     Thus $x_i \notin V(Q_\sigma)$ and $Q_\sigma \subseteq X_\sigma - vy$.
   - **$y$ is an endpoint of $Q_\sigma$, and the other endpoint $m^*$ lies in $\{x_{3 - i}\} \sqcup \{t \in T \setminus \{v\} : b_X(t) = 0\}$:**
     If $y$ were not an endpoint of $Q_\sigma$, then $Q_\sigma \subseteq X_\sigma - vy \subset X_\sigma$ would be an existing shortest $3$-bridge of $X_\sigma$ other than $P$, contradicting that $Q_\sigma$ is new. Cannot have $m^* = v$, else $Q_\sigma + vy$ is a $4$-cycle in $X_\sigma$, contradicting $\operatorname{girth}(X_\sigma) \ge 5$. Cannot have $m^* \in T \setminus \{v\}$ with $b_X(m^*) = 1$, because the bridge of $X_\sigma$ containing $m^*$ survives intact in $X'_\sigma$, whereas $Q_\sigma$ must be vertex-disjoint from all surviving bridges of $X'_\sigma$ (Theorem 2.2).
   - **Dichotomy for $Q_\sigma$:**
     - *If $V(Q_\sigma) \subseteq V(K)$:* then $Q_\sigma \subseteq K - vy$ has length $3$ from $y$ to $m^* \in T \setminus \{v\}$ with $b_X(m^*) = 0$. Since $\operatorname{dist}_K(v, m^*) \ge 3$ (Theorem 2.1), $\operatorname{dist}_{K - vy}(y, m^*) \ge 2$; and $\operatorname{dist}_{K - vy}(y, m^*) \ne 2$ (else extending by $vy$ gives a length-$3$ bridge between $v$ and $m^*$ in $X_\sigma$, contradicting $b_X(m^*) = 0$). Hence $\operatorname{dist}_{K - vy}(y, m^*) = 3$, i.e., $m^* \in R_y^{\mathrm{iso}}(X, P)$. Conversely, every $t \in R_y(X, P)$ yields a shortest $3$-bridge of $X'_\sigma$ in $K - vy$ from $y$ to $t$ (internal vertices automatically in $L(X'_\sigma)$ as $\rho(X'_\sigma) = 3$), which must be the unique new bridge $Q_\sigma$ — forcing $t$ to avoid all surviving bridges (hence $b_X(t) = 0$, so $R_y(X, P) = R_y^{\mathrm{iso}}(X, P)$) and forcing $|R_y(X, P)| = 1$ with unique path $Q_\sigma$ (by Unique Shortest Bridges in $X'_\sigma$)!
     - *If $Q_\sigma$ meets $V(P) \setminus \{x_i\}$:* let $x_s \in V(P) \setminus \{x_i\}$ be the first vertex of $V(P)$ along $Q_\sigma$ starting from $y$, preceded by $w \in B_{\sigma(s)} \subseteq W \setminus \{v\}$. By Theorem 2.1 ($\operatorname{dist}_K(v, w) \ge 3$), $|E(Q_\sigma[y \to w])| \ge \operatorname{dist}_{K - vy}(y, w) \ge \operatorname{dist}_K(v, w) - 1 \ge 2$. Adding $w x_s$ already accounts for $\ge 3 = |E(Q_\sigma)|$ edges; hence equality holds throughout, forcing $|E(Q_\sigma[y \to w])| = 2$ (so $w \in A_y \cap B_{\sigma(s)}$) and immediate termination at $x_s \in M(X'_\sigma) \cap (V(P) \setminus \{x_i\}) = \{x_{3 - i}\}$, i.e., $s = 3 - i$, $m^* = x_{3 - i}$, and $A_y \cap B_{\sigma(3 - i)} \ne \varnothing$.

4. **Proof that $R_y^{\mathrm{iso}}(X, P) \ne \varnothing$ via `(S4-ALT)`:**
   Suppose for contradiction that $R_y^{\mathrm{iso}}(X, P) = \varnothing$. By step 3, for every $\sigma \in S_4$ and every supported switch $X'_\sigma = X_\sigma - vy + v x_i \in \operatorname{supp}(f)$, necessarily $A_y \cap B_{\sigma(3 - i)} \ne \varnothing$. Mark each block $B_j$ ($0 \le j \le 3$) with $1$ if $A_y \cap B_j \ne \varnothing$ and $0$ otherwise. Because every pair $\{B_{\sigma(0)}, B_{\sigma(3)}\}$ must contain a $1$ for all $\sigma \in S_4$, at most one block can be marked $0$; hence at least three blocks are marked $1$.

   Choose $\sigma \in S_4$ so that $B_{\sigma(0)}, B_{\sigma(1)}, B_{\sigma(2)}$ are all marked $1$.
   - If $B_{\sigma(3)}$ is marked $0$, then $X_\sigma - vy + v x_0 \notin \operatorname{supp}(f)$ (since $x_3$ has no witness in $A_y \cap B_{\sigma(3)}$), so $X'_\sigma := X_\sigma - vy + v x_3 \in \operatorname{supp}(f)$ is forced; its surviving endpoint $x_0$ has immediately-inside neighbor $x_1$, whose block $B_{\sigma(1)}$ is marked $1$.
   - If $B_{\sigma(3)}$ is marked $1$, pick any $i \in \{0, 3\}$ with $X'_\sigma := X_\sigma - vy + v x_i \in \operatorname{supp}(f)$; whichever endpoint $x_{3 - i}$ survives, its immediately-inside neighbor on $P$ ($x_1$ if $i = 3$, $x_2$ if $i = 0$) has its block ($B_{\sigma(1)}$ or $B_{\sigma(2)}$) marked $1$.

   Reversing $P$ if $i = 0$, we obtain $X'_\sigma = X_\sigma - vy + v x_3 \in \operatorname{supp}(f)$ with new shortest $3$-bridge $Q_\sigma = (y, z, w, x_0)$ ($w \in A_y \cap B_{\sigma(0)}$) together with a witness $w' \in A_y \cap B_{\sigma(1)}$ joined to $y$ by a length-$2$ path $R' = (y, z', w')$ in $K - vy$. Put $K_1 := X'_\sigma - V(Q_\sigma)$ and $W_1 := V_\delta(K_1)$:
   - *Verify $x_1 \in W_1$ and $w' x_1 \in E(K_1)$:* We have $y, z \notin W$ (by $E(K[W]) = \varnothing$, since $vy, zw \in E(K)$ with $v, w \in W$), so $V(Q_\sigma) \cap W = \{w\} \subset B_{\sigma(0)}$ and $V(Q_\sigma) \cap V(P) = \{x_0\}$. Since $B_{\sigma(1)} \cap B_{\sigma(0)} = \varnothing$, $N_{X'_\sigma}(x_1) \cap V(Q_\sigma) = \{x_0\}$, giving $d_{K_1}(x_1) = \delta$, i.e., $x_1 \in W_1$. Also $w' \in B_{\sigma(1)} \subset W \setminus \{w\}$ avoids $V(Q_\sigma)$, so $w' x_1 \in E(K_1)$.
   - *Case $z' = z \in V(Q_\sigma)$:* Since $w' \in B_{\sigma(1)} \subset L(X_\sigma)$ and $w' \ne y$, we have $w' \in L(X'_\sigma)$, and $w'$ is adjacent to $z \in V(Q_\sigma)$; by pairwise disjointness of the exterior neighborhoods of $Q_\sigma$ in $X'_\sigma$, $w'$ has unique neighbor $z$ in $V(Q_\sigma)$, giving $w' \in W_1 \setminus \{x_1\}$ and $w' x_1 \in E(K_1)$, contradicting $E(K_1[W_1]) = \varnothing$!
   - *Case $z' \notin V(Q_\sigma)$:* Here $z' \in V(K) \setminus V(Q_\sigma) \subset V(K_1)$ (so $z' \ne x_1, y, w$). Moreover $z' \ne v$ (since $y z' \in E(K - vy)$ cannot be the deleted edge $vy$) and $z' \notin T \setminus \{v\}$ (else $(v, y, z')$ is a length-$2$ path in $K$ between distinct vertices of $W$, contradicting Theorem 2.1). Thus $z' \in L(X'_\sigma)$ is adjacent to $y \in V(Q_\sigma)$, so disjointness of $Q_\sigma$'s exterior neighborhoods yields $z' \in W_1 \setminus \{x_1\}$. Then $(z', w', x_1)$ is a length-$2$ path in $K_1$ between $z', x_1 \in W_1$, contradicting Theorem 2.1 ($C_{\mathrm{dist}}(K_1) = \varnothing$)!

   Contradiction! Therefore $R_y^{\mathrm{iso}}(X, P) \ne \varnothing$, and step 3 immediately yields $R_y(X, P) = R_y^{\mathrm{iso}}(X, P) = \{t^*\}$ with unique length-$3$ path $Q_{\mathrm{new}} = (y, c_2, c_3, t^*)$ in $K - vy$.

#### 3.4. Proof of Part 3 (Universal Bridge-to-Bridge Separation $\ge D_* + 2$ for ALL $D_* \ge 3$)
*(Audit note: In Design Note (Round 6) §II.2 eq. `(II.3)`, switching $X' = X_1 - vy + v x_0$ was claimed to "destroy $Q$" so as to reduce the bridge count to $\mu_3 - 1$. That claim is false because deleting $vy$ and adding $v x_0$ preserves $d(v) = \delta$, leaving $Q$ intact in $X'$. The proof below repairs `(II.3)` unconditionally for all $D_* \ge 3$ using the exact identity $K'_{Q_1} = X_1 - V(Q_1)$ together with Part 3.2.)*

Let $P, Q$ be distinct shortest $3$-bridges of $X \in \operatorname{supp}(f)$. By Lemma 3.A, $\operatorname{dist}_X(V(P), V(Q)) \ge D_* + 1$. Suppose for contradiction that $\operatorname{dist}_X(V(P), V(Q)) = D_* + 1$.

1. **Setup of the minimizing bridge-to-bridge witness:** Let $R = (p_*, w_1, \dots, w_{D_* - 1}, y, q_*)$ be a shortest path in $X$ between $V(P)$ and $V(Q)$ of length $D_* + 1$, where $p_* = x_r \in V(P)$, $q_* \in V(Q)$, and all $D_* \ge 3$ internal vertices $w_1, \dots, w_{D_* - 1}, y$ lie outside $V(P) \cup V(Q)$ (note $w_1 \ne y$ since $D_* \ge 3$). As in Lemma 3.A, apply fixed-vertex `(SPS)` to $Q$ to obtain $X_1 := (X - E(Q)) + Q_1 \in \operatorname{supp}(f)$, where $Q_1 = (v, q_1, q_2, q_3)$ is a shortest $3$-bridge on $V(Q)$ with endpoint $v := q_* \in T_P(X_1)$. Then $P$ remains a shortest $3$-bridge of $X_1$, $w_1 \in B_r(P; X_1)$, and $R' := (w_1, \dots, w_{D_* - 1}, y, v)$ lies in $K_P(X_1)$ with length $D_*$, so $(X_1, P, w_1, v)$ is a minimizing witness for $D_*$ with first edge $vy$.

2. **Switching $vy \to v x_{i_0}$ and the exact complement identity $K' = X_1 - V(Q_1)$:** By Global Contraction (`GLOBAL_CONTRACTION_AND_GENERAL_WALLS_ERC.md` Theorem 1.3), there exists $i_0 \in \{0, 3\}$ such that
   $$
   X' := X_1 - vy + v x_{i_0} \in \operatorname{supp}(f).
   $$
   In $X'$, $M(X') = (M(X_1) \setminus \{x_{i_0}\}) \sqcup \{y\}$ and $L(X') = (L(X_1) \setminus \{y\}) \sqcup \{x_{i_0}\}$. Because $y \notin V(Q_1)$ and $x_{i_0} \notin V(Q_1)$ (as $V(P) \cap V(Q_1) = \varnothing$), **$Q_1 = (v, q_1, q_2, q_3)$ survives intact as a shortest $3$-bridge of $X'$**, so $(X', Q_1) \in \mathscr{M}$. Write $K' := X' - V(Q_1)$ and $T' := T_{Q_1}(X') = M(X') \setminus \{v, q_3\}$. Because **both** the deleted edge $vy$ and the added edge $v x_{i_0}$ are incident to $v \in V(Q_1)$, deleting $V(Q_1)$ removes both edges, giving the exact identity
   $$
   K' = X' - V(Q_1) = X_1 - V(Q_1). \tag{18}
   $$
   Write the old bridge $P$ oriented from $x_{i_0}$ to $x_{3 - i_0}$ as $P = (x_{i_0}, u_1, u_2, x_{3 - i_0})$ (so $(u_1, u_2) = (x_1, x_2)$ if $i_0 = 0$ and $(x_2, x_1)$ if $i_0 = 3$). Because $V(P) \cap V(Q_1) = \varnothing$, all of $P$ lies inside $K'$. Moreover, in $X'$:
   - $x_{i_0} \in L(X')$ is adjacent to $v \in V(Q_1)$, so $x_{i_0} \in B_0(Q_1; X') \subseteq A(Q_1; X')$;
   - $x_{3 - i_0} \in M(X') \setminus V(Q_1) = T'$.
   Hence `(8)` gives
   $$
   D_* \le \operatorname{dist}_{K'}(x_{i_0}, x_{3 - i_0}) \le |E(P)| = 3. \tag{19}
   $$

3. **Case 1 ($D_* \ge 4$):** Equation `(19)` yields $4 \le D_* \le 3$, an immediate contradiction!

4. **Case 2 ($D_* = 3$):** By `(19)`, $\operatorname{dist}_{K'}(x_{i_0}, x_{3 - i_0}) = 3 = D_*$, so $(X', Q_1, x_{i_0}, x_{3 - i_0})$ is a minimizing witness for $D_* = 3$, with shortest path $P = (x_{3 - i_0}, u_2, u_1, x_{i_0})$ in $K'$ and first edge $x_{3 - i_0} u_2$.
   - Applying **Part 3.2** to the minimizing witness $(X_1, P, w_1, v)$ yields $t^* \in R_y^{\mathrm{iso}}(X_1, P) \subseteq T_P(X_1) \setminus \{v\}$ and a length-$3$ path $Q_{\mathrm{new}} = (y, c_2, c_3, t^*) \subseteq K_P(X_1) - vy \subset X'$. Because $y, t^* \in M(X')$ are distinct and $\rho(X') = 3$, $Q_{\mathrm{new}}$ is a shortest $3$-bridge of $X'$, giving **$b_{X'}(y) = 1 \ne 0$**.
   - Applying **Part 3.2** to the minimizing witness $(X', Q_1, x_{i_0}, x_{3 - i_0})$ along its first edge $x_{3 - i_0} u_2$ yields an element
     $$
     t^{**} \in R_{u_2}^{\mathrm{iso}}(X', Q_1) \subseteq T' \setminus \{x_{3 - i_0}\},
     $$
     satisfying $b_{X'}(t^{**}) = 0$ and $\operatorname{dist}_{K' - x_{3 - i_0} u_2}(u_2, t^{**}) = 3$.
   - Compare $T' \setminus \{x_{3 - i_0}\}$: since $M(X') = \{x_{3 - i_0}, y, v, q_3\} \sqcup (T_P(X_1) \setminus \{v, q_3\})$, we have
     $$
     T' \setminus \{x_{3 - i_0}\} = \{y\} \sqcup \big(T_P(X_1) \setminus \{v, q_3\}\big).
     $$
     Since $b_{X'}(y) = 1$ whereas $b_{X'}(t^{**}) = 0$, necessarily $t^{**} \ne y$, so **$t^{**} \in T_P(X_1) \setminus \{v, q_3\}$**.
   - Let $\Gamma = (u_2, s_1, s_2, t^{**})$ be a length-$3$ path in $K' - x_{3 - i_0} u_2$. By `(18)`, $K' - x_{3 - i_0} u_2 = (X_1 - V(Q_1)) - x_{3 - i_0} u_2 \subseteq X_1 - x_{3 - i_0} u_2$. Write $B(u_r) := N_{X_1}(u_r) \setminus V(P)$ ($r \in \{1, 2\}$) for the exterior attachment blocks of $P$ in $X_1$. Then $s_1 \in N_{X_1}(u_2) \setminus \{x_{3 - i_0}\} = \{u_1\} \sqcup B(u_2)$:
     - *If $s_1 = u_1$:* then $s_2 \in N_{X_1}(u_1) \setminus \{u_2\} = \{x_{i_0}\} \sqcup B(u_1)$. If $s_2 = x_{i_0}$, then $x_{i_0} t^{**} \in E(X_1)$ joins two vertices of $M(X_1)$, contradicting independence of $M(X_1)$. If $s_2 \in B(u_1)$, then $s_2 t^{**} \in E(K_P(X_1))$ joins $s_2 \in B(u_1) \subset W_P(X_1)$ to $t^{**} \in T_P(X_1) \subset W_P(X_1)$, contradicting $E(K_P(X_1)[W_P(X_1)]) = \varnothing$!
     - *If $s_1 \in B(u_2)$:* since the exterior blocks of $P$ in $X_1$ are pairwise disjoint, $s_1$ has unique neighbor $u_2$ in $V(P)$, so simplicity of $\Gamma$ ($s_2 \ne u_2$) gives $s_2 \notin V(P)$. Because $t^{**} \in T_P(X_1) \subset V(K_P(X_1))$, the subpath $(s_1, s_2, t^{**})$ lies wholly inside $K_P(X_1)$ and has length $2$ between distinct vertices $s_1, t^{**} \in W_P(X_1)$, contradicting Theorem 2.1 ($C_{\mathrm{dist}}(K_P(X_1)) = \varnothing$)!

Contradiction in both cases! Hence $\operatorname{dist}_X(V(P), V(Q)) \ge D_* + 2$ for all $D_* \ge 3$, proving Part 3.3.

#### 3.5. Proof of Part 4 (Isolated Contacts, Disjoint $(3, 4)$-Path Exchange, and Sharp Bridge Cap)

- **Proof of (a):** Let $(X, P, u, v)$ be any minimizing witness ($u \in B_r(P)$, $v \in T_P$, $\operatorname{dist}_{K_P}(u, v) = D_*$). If $v$ belonged to another shortest $3$-bridge $Q \ne P$ of $X$, prepending $x_r u$ to a shortest $u$–$v$ path in $K_P$ would give a path in $X$ from $x_r \in V(P)$ to $v \in V(Q)$ of length $D_* + 1$, contradicting Part 3.3 eq. `(10)`. Thus $b_X(v) = 0$. Similarly, any shortest path $(x_r, u, \dots, y, v)$ of length $D_* + 1$ has every vertex outside $V(P)$ at distance $\le D_* + 1 < D_* + 2$ from $V(P)$, hence disjoint from every shortest $3$-bridge $Q \ne P$ of $X$.

- **Proof of (b):** By Global Contraction (`GLOBAL_CONTRACTION_AND_GENERAL_WALLS_ERC.md` Theorem 1.3–1.4), there exists $i_0 \in \{0, 3\}$ (unique, with $\tilde{f}(X') = -\tilde{f}(X)$, under `(ERC)`) such that $X' := X - vy + v x_{i_0} \in \operatorname{supp}(f)$. By Part 3.2 and its proof (Step 3.3), $P$ is destroyed, all $\mu_3 - 1$ exterior bridges of $X$ survive intact, and the unique new shortest $3$-bridge of $X'$ is $Q_{\mathrm{new}} = (y, c_2, c_3, t^*) \subseteq K_P - vy$ where $t^* \in R_y^{\mathrm{iso}}(X, P) \subseteq T_P \setminus \{v\}$ satisfies $b_X(t^*) = 0$.
  Put $L_4 := (v, y, c_2, c_3, t^*)$.
  - *Simple & induced in $X$:* $v \notin V(Q_{\mathrm{new}})$ because $v \in M(X')$ whereas $c_2, c_3 \in L(X')$, $v \ne y$ ($y \in L(X)$), and $v \ne t^*$ ($t^* \in T_P \setminus \{v\}$). Because $\operatorname{girth}(X) \ge 5$, $L_4$ has no chord of length $2$ or $3$, and $v t^* \notin E(X)$ by independence of $M(X)$; hence $L_4$ is an induced length-$4$ path in $X$.
  - *Zero edges between $V(L_4)$ and $V(P)$:* Both $v, t^* \in T_P$ have zero neighbors in $V(P)$. Every internal vertex $w \in \{y, c_2, c_3\}$ satisfies $\min(\operatorname{dist}_{K_P}(w, v), \operatorname{dist}_{K_P}(w, t^*)) \le 2 < 3$, so by Theorem 2.1 ($\operatorname{dist}_{K_P}(a, b) \ge 3$ for distinct $a, b \in W_P$), $w \notin W_P$, hence $w$ has zero neighbors in $V(P)$.
  - *Distances `(11)` and zero edges to every exterior bridge $Q \ne P$:* Fix any shortest $3$-bridge $Q \ne P$ of $X$. Because $v$ and $t^*$ are isolated in $J_X$, both belong to $T_Q(X)$. Any path in $X$ from $w \in \{v, t^*\}$ to $V(Q)$ must hit $A(Q) \subseteq W_Q$ inside $K_Q$ (length $\ge D_*$ by `(8)`) before taking one final edge into $V(Q)$, proving $\operatorname{dist}_X(\{v, t^*\}, V(Q)) \ge D_* + 1$. By the triangle inequality along $L_4$, $\operatorname{dist}_X(\{y, c_3\}, V(Q)) \ge (D_* + 1) - 1 = D_*$ and $\operatorname{dist}_X(c_2, V(Q)) \ge (D_* + 1) - 2 = D_* - 1 \ge 2$ (as $D_* \ge 3$). In particular, $\operatorname{dist}_X(V(L_4), V(Q)) \ge 2$, so $V(L_4)$ is vertex-disjoint from and sends zero edges to $V(Q)$!
  - Hence $V_0 := V(P) \sqcup V(L_4)$ ($|V_0| = 9$) is independent in $H_{\mathrm{ext}} := X - E(P) - E(L_4)$, every vertex of $V_0$ has degree $(\delta - 1)$ or $((\delta + 1) - 2) = \delta - 1 = k$ in $H_{\mathrm{ext}}$, and every exterior shortest $3$-bridge $Q \ne P$ lies intact inside $H_{\mathrm{ext}} - V_0$.

- **Proof of (c):** By Part 4(b), any minimizing witness $(X, P, u, v)$ exhibits two distinct isolated minimum vertices $v, t^* \in M(X)$. Since $J_X$ is a matching of size $\mu_3$ on $q = |M(X)|$ vertices (Theorem 2.2), $2\mu_3 + 2 \le q$, giving `(12)`: $\mu_3 \le \lfloor (q - 2) / 2 \rfloor$.
  Now let $G$ be a connected $\{\delta, \delta+1\}$-bidegreed finite simple graph ($\delta \ge 2$, $M(G), L(G) \ne \varnothing$) admitting a nonisomorphic rival $H$. By `PARTIAL_PURE_AND_BIDEGREED_ERC.md` Theorem B, $q \ge \delta + 1$; by `MINPATH_PARITY_ERC.md` Corollary 1 and `TWO_PATH_EXCHANGE_ERC.md` Theorem 1.1, $\rho(G) = \rho(H) = 3$, so `(ERC)` (hence `(SK3-SYM)`) holds.
  - At $q = 4$: $q \ge \delta + 1 \implies \delta \in \{2, 3\}$, and `(12)` forces $\mu_3 \le 1$, hence $\mu_3 = 1$. Both $(\delta = 2, \mu_3 = 1)$ (`TWO_PATH_EXCHANGE_ERC.md` Theorem 3) and $(\delta = 3, q = 4)$ (`TWO_PATH_EXCHANGE_ERC.md` Theorem 2.1) are impossible!
  - At $q = 5$ with $\delta \in \{2, 3\}$: `(12)` forces $\mu_3 = 1$, contradicting `TWO_PATH_EXCHANGE_ERC.md` Theorem 3 ($\delta = 2, \mu_3 = 1$) and Theorem 5 ($\delta = 3, q = 5, \mu_3 = 1$). $\square$

---

## 3. Signed-Kernel Transfer Matrix and Independent Finite Verification

### 3.1. Exact hypothesis dependency table

| Theorem / Result | `(SK3)` (no $\operatorname{Sym}(V)$) | `(SK3-SYM)` (arbitrary real kernel, const $\mu_3$) | `(ERC)` (two-orbit ternary) |
|---|---|---|---|
| No shared interior vertex of distinct $3$-bridges (Thm 1.1) | **Yes** | Yes | Yes |
| $c_0 = c_1 = c_2 = c_3$ & regular components of $J_X$ (Thm 1.2) | No (needs `(S4-ALT)` + const $\mu_3$) | **Yes** | Yes |
| $C_{\mathrm{dist}}(K_P) = \varnothing$ & pairwise disjoint $3$-bridges (Thm 2) | No | **Yes** | Yes |
| Occupied-any separation $\ge D_*$ & excursions $\ge D_* + 2$ (Thm 3.1) | No | **Yes** | Yes |
| No endpoint-to-endpoint teleportation $R_y = R_y^{\mathrm{iso}} = \{t^*\}$ (Thm 3.2) | No | **Yes** | Yes |
| Bridge-to-bridge separation $\operatorname{dist}_X(V(P), V(Q)) \ge D_* + 2$ (Thm 3.3) | No | **Yes** | Yes |
| Isolated contacts, induced $L_4$, cap $\mu_3 \le \lfloor (q - 2) / 2 \rfloor$ (Thm 3.4) | No | **Yes** (existence of $i_0$) | **Yes** (unique opposite-sign $i_0$) |

### 3.2. Independent finite falsification checks (`exp45_bridge_regularity_and_cdist.py`)

Although every proof in §2 is completely computer-free, we ran an exhaustive finite falsification suite in `exp45_bridge_regularity_and_cdist.py` covering Design Note (Round 6)'s `exp45` specification plus the $D_* = 3$ bridge-separation repair (all checks passed with **0 counterexamples**):

1. **Test 1a (Single-vertex link-set dichotomy, $c = 0, \dots, 6$):** Across all $c \in \{0, \dots, 6\}$, $\deg_J(t) \in \{0, \dots, c + 2\}$, and all $15$ nonempty subsets $I(t) \subseteq [4]$, **0** triples survive with $|I(t)| \in \{2, 3\}$; only the $28$ singleton triples ($|I(t)| = 1, \deg_J(t) = c$) and $6$ full triples ($|I(t)| = 4, \deg_J(t) = c - 1, c \ge 1$) survive.
2. **Test 1b (Edge-regularity difference vectors, all $256$ pairs):** Out of all $16 \times 16 = 256$ ordered pairs $(I(t), I(s))$, exactly $18$ have constant difference $|I(t) \cap E| - |I(s) \cap E|$ over all $6$ pairs $E \in \binom{[4]}{2}$: the $16$ diagonal pairs $I(t) = I(s)$ and the $2$ complementary pairs $(\varnothing, [4])$, $([4], \varnothing)$; in particular, $|I(t)| = 1$ forces $I(s) = I(t)$ with $0$ exceptions.
3. **Test 1c (Full actual bridge-graph component-regularity solver, $c = 0, \dots, 6$):**
   - Exact exhaustive coverage of **$20{,}705{,}287$** labeled `(graph J, balanced link-multiset)` pairs across $|T| \in \{0, \dots, 6\}$ ($c \le 6$) yields $790$ valid solutions when $4$-link sets and $c = 0$ are permitted, **$0$** solutions with any $|I(t)| \in \{2, 3\}$, and **$0$** solutions with $c > 0$ once $4$-link sets are excluded.
   - Explicit **negative controls** when $4$-link sets ARE allowed: $K_c$ on $c$ four-link vertices passes all $6$ endpoint-pair regularity checks for every $c = 1, \dots, 6$, and a $5$-vertex mixed $(4\text{-link} + 0\text{-link})$ connected component passes at $c = 3$, proving Step 2.2's exclusion of $|I(t)| = 4$ is genuinely indispensable.
   - After excluding $4$-link sets, exhaustive capacity checks confirm **$0$** solutions for every $c \in \{1, \dots, 6\}$.
4. **Test 2 (Step 2.2 $x_1 x_3$ incidence check):** Confirms $\{0, 3\} \subseteq I'(x_3)$ uniquely forces $I'(x_3) = \{0, 1, 2, 3\}$ and all $6$ vertices $(a_0, w, b_1, x_0, b_3, x_3)$ lie in pairwise disjoint strata.
5. **Test 3 (Theorem 3.2 `(S4-ALT)` marking check):** Exhaustive check over all $2^4 = 16$ binary block-marking patterns confirms exactly $5$ patterns (all of weight $\ge 3$) cover every endpoint pair $\{\sigma(0), \sigma(3)\}$, and all $5$ admit a killer permutation $\sigma \in S_4$.
6. **Test 4 (Theorem 3.3 bridge-separation audit & earlier §II.2 bug check):** Confirms on explicit finite models ($\delta = 3$, all $r \in \{0, 1, 2, 3\}$, $i_0 \in \{0, 3\}$) that $Q_1$ survives intact in $X' = X_1 - vy + v x_{i_0}$ (refuting earlier §II.2's "destroys $Q$" claim), confirms $K' = X' - V(Q_1) = X_1 - V(Q_1)$ and $\operatorname{dist}_{K'}(x_{i_0}, x_{3 - i_0}) \le 3$ (killing all $D_* \ge 4$), and exhaustively checks all $3$-step stratum walks $(u_2, s_1, s_2, t^{**})$ in $X_1 - x_{3 - i_0} u_2$, confirming the sole surviving stratum walk $(u_2, B(u_2), V(K_P) \setminus W_P, T_P \setminus \{v, q_3\})$ is forbidden by $C_{\mathrm{dist}}(K_P) = \varnothing$ (forcing $R_{u_2}^{\mathrm{iso}}(X', Q_1) = \varnothing$ at $D_* = 3$).
7. **Test 5 (Bridge cap check):** Verifies $\mu_3 \le \lfloor (q - 2) / 2 \rfloor$ forces $\mu_3 = 0$ at $q = 3$ and $\mu_3 = 1$ at $q \in \{4, 5\}$.
