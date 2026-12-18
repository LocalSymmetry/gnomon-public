# Global Marked-Complement Contraction, Unconditional Exclusion of Endpoint-to-Endpoint Teleportation, $C_-(K)$ Vacancy Cliques, and the General Co-Occurring Bridge Wall in Regime 1

Research note · 18 December 2026 · Four completely elementary, computer-free, **parameter-free** theorems for Regime 1 (connected $\{\delta, \delta+1\}$-bidegreed finite simple graphs, **all $\delta \ge 2$, all odd $\rho \ge 3$, all $q \ge \delta + 1$**), executing earlier (`xhigh`) Round 5 Priorities 1 & 3:
1. **Theorem 1 (Global Marked-Complement Contraction — arbitrary $\mu_\rho \ge 1$ & exact signed-kernel transfer):** minimizes active boundary distance globally over all marked realizations $(X, P) \in \mathscr{M}$, unconditionally eliminating every internal residual switch $s \in T_P \setminus \{v\}$ without unique-bridge or single-complement-type assumptions, and transferring verbatim to signed high-core kernels $F_C$;
2. **Theorem 2 (Vacancy Locking, Unconditional Exclusion of Endpoint-to-Endpoint Teleportation at $\mu_\rho = 1$, and Disjoint $(\rho, \rho+1)$-Path Exchange):** establishes full alternating $\operatorname{Sym}(C)$ vacancy locking under `(RB)+(NTR)` for all $k = \delta - 1 \ge 1$, proves $R_y \ne \varnothing$ unconditionally at $\mu_\rho = 1$ across all $\delta \ge 2$, odd $\rho \ge 3$, $q \ge \delta + 1$, and reduces every minimizing unique-bridge switch to a disjoint $(\rho, \rho+1)$-path exchange;
3. **Theorem 3 (Unconditional $\mu_\rho$-Constancy, Universal Distance-$(\rho-1)$ Separation, Exact $\mu_\rho$-Decomposition, and $C_-(K)$ Vacancy-Clique Classification — arbitrary $\mu_\rho \ge 1$):** proves $\mu_\rho(G) = \mu_\rho(H)$ via Kelly's Lemma ($m \ge \frac{9\rho - 3}{2} > \rho + 2$), proves $\operatorname{dist}_{K_P}(a, b) \ge \rho - 1$ and the exact decomposition $\mu_\rho = 1 + c_0 + c_\rho + e(\mathcal{B}_\rho^*(K)[T])$ unconditionally (resolving earlier Candidate D without extra decomposition hypotheses), proves every connected component of $C_-(K)$ is a locked clique $K_s$ ($1 \le s \le \rho + 2$), and proves subdivided-$K_s$ rigidity ($s \le \delta + 1$) whenever $C$ occupies two cyclically adjacent blocks;
4. **Theorem 4 (General Co-Occurring Bridge Degree Wall & Quadratic Level Set — arbitrary $\mu_\rho \ge 1$ under $C_- \equiv \varnothing$):** proves $\Delta(\mathcal{B}_\rho^*(K)) \le \delta$, $\mu_\rho = 1 + e(\mathcal{B}_\rho^*(K)[T]) \le 1 + \lfloor \frac{\delta(q - 2)}{2} \rfloor$, and the constant quadratic level-set identity whenever $C_-(K_P) = \varnothing$ on all marked complements.

Built directly on `MINPATH_PARITY_ERC.md`, `STAR_FIBER_ERC.md`, `PARTIAL_PURE_AND_BIDEGREED_ERC.md`, `RECTANGULAR_MINBRIDGE_FIBERS_ERC.md`, `REGIME1_Q3_CLOSURE_AND_DIHEDRAL_FIBERS_ERC.md`, `MINSTAR_MATCHING_AND_ASYMPTOTIC_REGIME1_ERC.md`, `UNIQUE_BRIDGE_CONNECTEDNESS_AND_SURGERY_ERC.md`, and `DELTA4_Q5_COMPLETE_CLOSURE_ERC.md`. All proofs below are 100% computer-free; independent finite falsification checks are recorded in `exp38_check_pillars_ABCD.py` (§3).

---

## 1. Setup and Main Theorems

### 1.1. Signed-kernel framework vs. two-orbit ERC rival pairs

To track precisely what transfers to signed high-core kernels $F_C$ (`STAR_FIBER_ERC.md` Corollary 4) without silently invoking two-orbit support or $\operatorname{Sym}(V)$-invariance, we distinguish two levels of hypotheses on a finite vertex set $V$ ($|V| \ge 4$) and parameters $\delta \ge 2$, odd $\rho \ge 3$, $q \ge \delta + 1$, $m \ge 4$:

- **Signed Regime-1 Kernel `(SK)`:** $f : \mathcal{G}_m(V) \to \mathbb{R}$ is a nonzero real-valued function on $m$-edge simple graphs on $V$ satisfying:
  - **(SK1) Edge-deck annihilation ($Df = 0$):** for every $(m - 1)$-edge simple graph $R$ on $V$, $\sum_{Y \supset R} f(Y) = 0$;
  - **(SK2) Uniform Regime-1 support invariants:** every $X \in \operatorname{supp}(f)$ is connected, $\{\delta, \delta+1\}$-bidegreed with $|M(X)| = q$ ($M(X) := V_\delta(X)$, $L(X) := V_{\delta+1}(X)$), independent $M(X)$, common odd minimum $(\delta, \delta+1)$-bridge-path length $\rho(X) = \rho \ge 3$, and global girth $\operatorname{girth}(X) \ge \rho + 2$.
  *(Note: Both connected $\{\delta, \delta+1\}$-bidegreed ERC rival measures $f = \frac{\mathbf{1}_{\mathcal{L}(G)}}{|\mathcal{L}(G)|} - \frac{\mathbf{1}_{\mathcal{L}(H)}}{|\mathcal{L}(H)|}$ and unmasked connected $\{r, r+1\}$-bidegreed high-core measures $f_C$ with $r = \delta(C) \ge d + 2 \ge 3$ and odd $\rho(C) \ge 3$ satisfy `(SK)` unconditionally by `STAR_FIBER_ERC.md` Corollary 4, `RECTANGULAR_MINBRIDGE_FIBERS_ERC.md` Theorem 1, and `MINSTAR_MATCHING_AND_ASYMPTOTIC_REGIME1_ERC.md` Theorem 1.)*

- **Two-Orbit ERC Rival Pair `(ERC)`:** $G$ is a connected $\{\delta, \delta+1\}$-bidegreed finite simple graph on $V$ with $\delta \ge 2$, $M(G) \ne \varnothing$, $L(G) \ne \varnothing$, admitting a nonisomorphic edge-deck rival $H$ ($\mathcal{ED}(H) = \mathcal{ED}(G)$), and $f(X) := \frac{\mathbf{1}_{\mathcal{L}(G)}(X)}{|\mathcal{L}(G)|} - \frac{\mathbf{1}_{\mathcal{L}(H)}(X)}{|\mathcal{L}(H)|}$. By `RECTANGULAR_MINBRIDGE_FIBERS_ERC.md` Theorems 1–2 and `REGIME1_Q3_CLOSURE_AND_DIHEDRAL_FIBERS_ERC.md` Theorems 1–2, `(ERC)` implies `(SK)` together with $|\operatorname{Aut}(H)| = |\operatorname{Aut}(G)|$ (so $|\mathcal{L}(H)| = |\mathcal{L}(G)|$ and $\tilde{f}(X) := |\mathcal{L}(G)| f(X) \in \{-1, 0, +1\}$) and $\operatorname{Sym}(V)$-invariance of $f$, giving `(ROT)` and `(REV)` on every bridge fiber $\tilde{g}_K$.

### 1.2. Marked graphs and bridge-complement notation

Under `(SK)`, define the finite nonempty family of **marked graphs**
$$
\mathscr{M} := \big\{(X, P) : X \in \operatorname{supp}(f),\; P = (x_0, x_1, \dots, x_\rho) \text{ is a shortest }\rho\text{-bridge of } X\big\}.
$$
Set $n := \rho + 1$ (even, $n \ge 4$), $k := \delta - 1 \ge 1$, and $t := q - 2 \ge k$. For each $(X, P) \in \mathscr{M}$, write:
- $K_P := X - V(P)$ and $W_P := V_\delta(K_P)$ ($|W_P| = nk + t$);
- $B_i(P) := N_X(x_i) \setminus V(P)$ ($0 \le i \le \rho$, pairwise disjoint $k$-subsets of $L(X)$), $A(P) := \bigsqcup_{i=0}^\rho B_i(P)$ (the **attached** boundary set), and $T_P := M(X) \setminus \{x_0, x_\rho\}$ (the **residual** minimum set, $|T_P| = t$), so $W_P = A(P) \sqcup T_P$;
- $g_{K_P}(B_0, \dots, B_\rho; T') := f\!\big(K_P + P + \bigcup_{i=0}^\rho x_i B_i\big)$ on ordered partitions $(B_0, \dots, B_\rho; T')$ of $W_P$ ($|B_i| = k$, $|T'| = t$), and under `(ERC)`, $\tilde{g}_{K_P} := |\mathcal{L}(G)| g_{K_P} \in \{-1, 0, +1\}$.

Define the **global minimum active boundary distance**
$$
D_* := \min\Big\{\operatorname{dist}_{K_P}(u, v) : (X, P) \in \mathscr{M},\; u \in A(P),\; v \in W_P \setminus \{u\},\; \operatorname{dist}_{K_P}(u, v) < \infty\Big\}. \tag{1}
$$

---

### Theorem 1 (Theorem A — Global Marked-Complement Contraction & Signed-Kernel Transfer)
Let $f$ satisfy the **Signed Regime-1 Kernel** hypotheses `(SK)` (all $\delta \ge 2$, odd $\rho \ge 3$, $q \ge \delta + 1$, **arbitrary $\mu_\rho \ge 1$**, arbitrary number of orbits and complement isomorphism types). Then:
1. **(Universal bridge-complement independence & finiteness of $D_*$)** Every $(X, P) \in \mathscr{M}$ satisfies $E(K_P[W_P]) = \varnothing$, every connected component $K_j$ of $K_P$ meets both $A(P)$ and $W_P$ with $|V(K_j) \cap W_P| \ge 2$, and $2 \le D_* < \infty$.
2. **(Residual-endpoint minimizing witness)** There exists a minimizing marked realization $(X, P) \in \mathscr{M}$ together with $u \in B_i(P)$ (for some $0 \le i \le \rho$) and $v \in T_P$ achieving $\operatorname{dist}_{K_P}(u, v) = D_*$.
3. **(Unconditional exclusion of internal switches & exact 3-term card equation)** Let $(X, P) \in \mathscr{M}$, $u \in B_i(P)$, $v \in T_P$ be **any** minimizing realization of (1) ($\operatorname{dist}_{K_P}(u, v) = D_*$), and let $vy$ be the first edge of any shortest $v$–$u$ path in $K_P$ (so $y \in N_{K_P}(v) \subseteq V_{\delta+1}(K_P)$). Then **no** residual vertex $s \in T_P \setminus \{v\}$ satisfies $X - vy + vs \in \operatorname{supp}(f)$. Equivalently, for the deficient card $Z := X - vy$,
   $$
   f(X) + f(Z + v x_0) + f(Z + v x_\rho) = 0, \tag{2}
   $$
   so at least one of $Z + v x_0$ and $Z + v x_\rho$ lies in $\operatorname{supp}(f)$.
4. **(Two-orbit ERC sharpening)** Under `(ERC)` (where $f(Y) \in \{0, \pm |\mathcal{L}(G)|^{-1}\}$), **exactly one** of $Z + v x_0$ and $Z + v x_\rho$ lies in $\operatorname{supp}(f)$, with coefficient $-f(X)$.

*(Signed-kernel boundary: Parts 1–3 hold verbatim for every unmasked connected $\{r, r+1\}$-bidegreed high-core kernel $F_C$ under `STAR_FIBER_ERC.md` Corollary 4 without assuming `(ROT)`, two orbits, $\mu_\rho = 1$, or constant complement type; Part 4 is the sole step using equal-magnitude ternary coefficients from `(ERC)`.)*

---

### Theorem 2 (Lemma B1 & Theorem B — Vacancy Locking, Unconditional Exclusion of Endpoint-to-Endpoint Teleportation at $\mu_\rho = 1$, and Disjoint Path Exchange)

#### Part 1 (Lemma B1 — Abstract Vacancy Locking under `(RB)+(NTR)`)
Let $n \ge 1$, $k \ge 1$, $t \ge 1$, let $W$ be a set of size $nk + t$, and let $g \not\equiv 0$ be **any** real-valued function on ordered partitions $\pi = (B_0, \dots, B_{n-1}; T)$ of $W$ ($|B_i| = k$, $|T| = t$) satisfying Rectangular Bridge-Fiber Annihilation `(RB)` at every role $i \in \{0, \dots, n-1\}$. Let $H = (W, E_H)$ be any simple graph on $W$ satisfying the **No-Two-Residuals property**:
$$
\forall\, \pi = (B_0, \dots, B_{n-1}; T) \in \operatorname{supp}(g),\qquad E(H[T]) = \varnothing. \tag{NTR}
$$
Then for every connected component $C$ of $H$:
1. Every $\pi \in \operatorname{supp}(g)$ satisfies $|C \cap T(\pi)| \le 1$.
2. Whenever $\pi_0 = (B_0, \dots, B_{n-1}; T_0) \in \operatorname{supp}(g)$ has $C \cap T_0 = \{v\}$ (which holds for every $v \in C$ for at least one $\pi_0 \in \operatorname{supp}(g)$, by universal $T$-coverage from `(RB)`), the remaining $|C| - 1$ vertices of $C \setminus \{v\}$ occupy **pairwise distinct** blocks $B_{i_1}, \dots, B_{i_{|C|-1}}$ (in particular **$|C| \le n + 1$**), and for every permutation $\sigma \in \operatorname{Sym}(C)$, the partition $\sigma \cdot \pi_0$ obtained by applying $\sigma$ to the labels in $C$ while fixing $W \setminus C$ pointwise satisfies
   $$
   g(\sigma \cdot \pi_0) = \operatorname{sgn}(\sigma)\, g(\pi_0). \tag{VL}
   $$

*(Signed-kernel note: Part 1 transfers verbatim to any signed kernel `(SK)` — including high cores $F_C$ — both for $H = C_{\le \rho - 1}(K_P) := (W_P, \{\{a, b\} : \operatorname{dist}_{K_P}(a, b) \le \rho - 1\})$ at arbitrary $\mu_\rho \ge 1$, and for $H = \Lambda_{K_P} := (W_P, \{\{a, b\} : \operatorname{dist}_{K_P}(a, b) = \rho\})$ whenever $\mu_\rho(X) = 1$ for all $X \in \operatorname{supp}(f)$.)*

#### Part 2 (Theorem B — Unconditional Exclusion of Endpoint-to-Endpoint Teleportation at $\mu_\rho = 1$)
Let $(G, H)$ satisfy `(ERC)` (all $\delta \ge 2$, odd $\rho \ge 3$, $q \ge \delta + 1$) with **$\mu_\rho(G) = \mu_\rho(H) = 1$**. Let $(X, P) \in \mathscr{M}$, $u \in B_i(P)$, $v \in T_P$, and $vy \in E(K_P)$ be **any** minimizing realization of (1) as in Theorem 1.3 (with $K := K_P$, $W := W_P$, $T := T_P$). Define
$$
A_y := \big\{w \in W \setminus \{v\} : \operatorname{dist}_{K - vy}(y, w) = \rho - 1\big\}, \qquad R_y := \big\{t \in T \setminus \{v\} : \operatorname{dist}_{K - vy}(y, t) = \rho\big\}. \tag{3}
$$
Then unconditionally:
$$
\boxed{R_y \ne \varnothing.} \tag{4}
$$
*(Remark: The proof uses only `(SK)`, `(ROT)` on bridge fibers, and $\mu_\rho \equiv 1$ — not ternarity or constant complement type — so Part 2 holds for any $\operatorname{Sym}(V)$-invariant signed kernel with $\mu_\rho \equiv 1$.)*

#### Corollary 2.3 (Disjoint $(\rho, \rho+1)$-Path Exchange & Case-I Spacing)
Under the hypotheses of Part 2, for the deficient card $Z := X - vy$:
1. $|R_y| = 1$, say $R_y = \{t^*\}$, and there is a **unique** shortest path $Q = (y, \dots, t^*)$ of length $\rho$ from $y$ to $t^*$ in $K - vy$; moreover $V(P)$, $V(Q)$, and $\{v\}$ are **pairwise disjoint**.
2. Up to reversing $P$, the unique opposite-sign completion of $Z$ is $X' := Z + v x_0 \in \operatorname{supp}(f)$ (with $f(X') = -f(X)$), in which $Q$ is the unique shortest $\rho$-bridge while $(v, x_0, x_1, \dots, x_\rho)$ is a $(\delta, \delta+1)$-bridge path of length $\rho + 1$; conversely, in $X = Z + vy$, $P$ is the unique shortest $\rho$-bridge while $(v, y, \dots, t^*)$ is a $(\delta, \delta+1)$-bridge path of length $\rho + 1$.
3. No two cyclically consecutive attachment blocks $B_j(P), B_{j+1 \bmod n}(P)$ can both intersect $A_y$ (in particular, $|A_y \cap B_\rho(P)| = 0$ when $X' = Z + v x_0$, and $A_y$ meets at most $n/2$ blocks of $P$).

---

### Theorem 3 (Unconditional $\mu_\rho$-Constancy, Distance-$(\rho-1)$ Separation, Exact $\mu_\rho$-Decomposition, and $C_-(K)$ Vacancy Cliques — Arbitrary $\mu_\rho \ge 1$)
Let $(G, H)$ satisfy `(ERC)` (all $\delta \ge 2$, odd $\rho \ge 3$, $q \ge \delta + 1$, **arbitrary $\mu_\rho \ge 1$**). Then:
1. **(Unconditional $\mu_\rho$-constancy & universal preliminary separation)** The rival pair has common shortest-bridge count $\mu_\rho := \mu_\rho(G) = \mu_\rho(H)$. For every $(X, P) \in \mathscr{M}$ ($K := K_P$, $W := W_P$), every distinct pair $a, b \in W$ satisfies
   $$
   \operatorname{dist}_K(a, b) \ge \rho - 1. \tag{SEP-}
   $$
2. **(Exact universal $\mu_\rho$-decomposition & period-2 endpoint-link law)** Define the distance-$(\rho-1)$ graph $C_-(K) := \big(W,\, \{\{a, b\} : \operatorname{dist}_K(a, b) = \rho - 1\}\big)$ and the co-occurring distance-$\rho$ graph $\mathcal{B}_\rho^*(K) := \big(W,\, \{\{a, b\} : \operatorname{dist}_K(a, b) = \rho \text{ and } \exists\, Y \in \operatorname{supp}(\tilde{g}_K) \text{ with } a, b \in T'(Y)\}\big)$. For every $Y = (B_0, \dots, B_\rho; T) \in \operatorname{supp}(\tilde{g}_K)$, setting $c_j(Y) := e_{C_-(K)}(T, B_j)$ ($j \in \mathbb{Z}/n\mathbb{Z}$),
   $$
   \mu_\rho = 1 + c_0(Y) + c_\rho(Y) + e\big(\mathcal{B}_\rho^*(K)[T]\big), \tag{5}
   $$
   and consequently $c_j(Y)$ is **period-2** on $\mathbb{Z}/n\mathbb{Z}$:
   $$
   c_{j + 2}(Y) = c_j(Y) \qquad \forall\, j \in \mathbb{Z}/n\mathbb{Z}. \tag{6}
   $$
3. **(Unconditional $C_-(K)$ Vacancy-Clique Classification — proof of earlier Candidate D)** Every connected component $C$ of $C_-(K)$ is a **clique $K_s$** ($1 \le s \le \rho + 2$) obeying Lemma B1's full alternating $\operatorname{Sym}(C)$ vacancy locking.
4. **(Adjacent-block subdivided-$K_s$ rigidity)** If a clique component $C \cong K_s$ ($s \ge 3$) of $C_-(K)$ occupies two cyclically adjacent blocks $B_r, B_{r+1 \bmod n}$ in some $Y \in \operatorname{supp}(\tilde{g}_K)$ with $C \cap T(Y) \ne \varnothing$ (which holds automatically whenever $s > \frac{\rho + 3}{2}$), then every pair in $C$ is joined by a **unique** shortest length-$(\rho - 1)$ path in $K$, and all $\binom{s}{2}$ such paths are **pairwise internally vertex-disjoint** (so $C$ is realized as a $(\rho - 2)$-subdivided $K_s$ in $K$). In particular, **$s \le \delta + 1$**, and no full clique $K_{\rho + 2}$ can exist in $C_-(K)$ whenever $\rho \ge \delta$.

---

### Theorem 4 (Theorem C — General Co-Occurring Bridge Wall & Quadratic Level Set — Arbitrary $\mu_\rho \ge 1$)
Let $(G, H)$ satisfy `(ERC)` (all $\delta \ge 2$, odd $\rho \ge 3$, $q \ge \delta + 1$, arbitrary $\mu_\rho \ge 1$), and suppose every marked complement satisfies
$$
C_-(K_P) = \varnothing \qquad \forall\, (X, P) \in \mathscr{M} \qquad \Big(\Longleftrightarrow\ \operatorname{dist}_{K_P}(a, b) \ge \rho \quad \forall\, a \ne b \in W_P\Big). \tag{7}
$$
Then for every $(X, P) \in \mathscr{M}$ ($K := K_P$, $W := W_P$):
1. **(Strong directional exclusion)** For every edge $ab \in E(\mathcal{B}_\rho^*(K))$ with unique length-$\rho$ path $Q = (a, y_1, \dots, y_{\rho - 1}, b)$ in $K$, **no** vertex $w \in W \setminus \{a, b\}$ can be reached from $a$ by a path of length $\rho$ in $K$ starting with the same first edge $a y_1$.
2. **(Co-occurring bridge degree wall)**
   $$
   \Delta\big(\mathcal{B}_\rho^*(K)\big) \le \delta. \tag{8}
   $$
3. **(Exact internal $\mu_\rho$-formula, improved cap, and quadratic level set)** For every $Y = (B_0, \dots, B_\rho; T) \in \operatorname{supp}(\tilde{g}_K)$, writing $z_w(Y) := \mathbf{1}_{\{w \in T\}}$,
   $$
   \mu_\rho = 1 + e\big(\mathcal{B}_\rho^*(K)[T]\big) = 1 + \sum_{ab \in E(\mathcal{B}_\rho^*(K))} z_a(Y)\, z_b(Y) \le 1 + \left\lfloor \frac{\delta(q - 2)}{2} \right\rfloor. \tag{9}
   $$

*(Signed-kernel transfer note: Theorem 4 transfers verbatim to any signed kernel `(SK)` whose bridge fibers additionally satisfy `(ROT)` and uniform $C_-(K_P) = \varnothing$ on $\mathscr{M}$, with $\mu_\rho(Y) = 1 + e(\mathcal{B}_\rho^*(K)[T(Y)]) \le 1 + \lfloor \frac{\delta(q - 2)}{2} \rfloor$ for each $Y \in \operatorname{supp}(g_K)$.)*

---

## 2. Complete Computer-Free Proofs

### Step 1. Proof of Theorem 1 (Global Marked-Complement Contraction)

Assume $f$ satisfies `(SK)`. Because $f \not\equiv 0$ and every $X \in \operatorname{supp}(f)$ is connected with $|M(X)| = q \ge 3$ and $\rho(X) = \rho < \infty$, the set $\mathscr{M}$ is finite and nonempty.

1. **Rectangular annihilation `(RB)` and proximity matching under `(SK)`:**
   Fix any $(X, P) \in \mathscr{M}$ ($P = (x_0, \dots, x_\rho)$, $K := K_P$, $W := W_P$). Inspection of `RECTANGULAR_MINBRIDGE_FIBERS_ERC.md` Step 2 shows that the proof of inducedness of $P$, pairwise disjointness of $B_0(P), \dots, B_\rho(P) \subset L(X)$ of size $k = \delta - 1$, $W = B_0(P) \sqcup \dots \sqcup B_\rho(P) \sqcup T_P$, and `(RB)` for $g_K$ uses **only** `(SK1)` ($Df = 0$) and `(SK2)` (never $\operatorname{Sym}(V)$-invariance or two-orbit support). Likewise, `MINSTAR_MATCHING_AND_ASYMPTOTIC_REGIME1_ERC.md` Step 1 shows that for every $Y \in \operatorname{supp}(f)$ and every $u \in M(Y)$, setting $L_u := Y - u$ and $U := V_\delta(L_u)$, every distinct $a, b \in U$ satisfies $\operatorname{dist}_{L_u}(a, b) \ge \rho - 1$ and the distance-$(\rho - 1)$ graph $D_{L_u}$ on $U$ is a **matching** — again using only `(SK1)` and `(SK2)`.

2. **Proof of Part 1 ($E(K[W]) = \varnothing$ and $2 \le D_* < \infty$):**
   - *Universal $T$-coverage & component floor:* For any $w_0 \in W$, if $w_0 \in T_P$, then $X \in \operatorname{supp}(g_K)$ has $w_0 \in T_P(X)$; if $w_0 \in B_r(P)$, applying `(RB)` at role $r$ with $B_r^- := B_r(P) \setminus \{w_0\}$ yields $\sum_{w \in \{w_0\} \cup T_P} g_K(\dots, B_r^- \cup \{w\}, \dots) = 0$ with nonzero $w = w_0$ summand $f(X)$, so some $w_1 \in T_P$ produces $Y_1 \in \operatorname{supp}(g_K)$ with $w_0 \in T_P(Y_1)$. Because every $Y \in \operatorname{supp}(g_K) \subseteq \operatorname{supp}(f)$ is connected, every connected component $K_j$ of $K$ must intersect $A(P)$ (else $K_j$ is disconnected from $P$ in $X$) and cannot have $V(K_j) \cap W = \{w_0\}$ (else $K_j$ is disconnected from $P$ in $Y_1$). Thus $|V(K_j) \cap W| \ge 2$ for every component $K_j$, so every $(X, P) \in \mathscr{M}$ contains a finite-distance pair $(u, v)$ with $u \in A(P)$ and $v \in W \setminus \{u\}$. Hence $D_* < \infty$.
   - *Proof of $E(K[W]) = \varnothing$ (without `(ROT)`):* Suppose for contradiction $ab \in E(K)$ for distinct $a, b \in W$. If $a, b \in T_P$, then $ab \in E(X[M(X)])$, contradicting independence of $M(X)$. If $a, b \in A(P)$ (say $a \in B_i(P), b \in B_j(P)$, allowing $i = j$ when $k \ge 2$), apply `(RB)` at role $i$ with $B_i^- := B_i(P) \setminus \{a\}$; since $b \ne a$, $b$ stays in $B_j$ (or in $B_i^-$ when $i = j$) in every summand, so `(RB)` produces $Y \in \operatorname{supp}(g_K)$ with $a \in T_P(Y)$ and $b \in B_j(Y)$. Thus in all remaining cases there exists $Y \in \operatorname{supp}(g_K)$ with $a \in T_P(Y) \subset M(Y)$ and $b \in B_r(Y)$ for some $0 \le r \le \rho$.
     - If $r \in \{0, \rho\}$, then $(x_r, b, a)$ is a path of length $2$ between $x_r, a \in M(Y)$, contradicting $\rho(Y) = \rho \ge 3$.
     - If $1 \le r \le \rho - 1$, then $\gamma_1 := (x_0, \dots, x_r, b, a)$ (length $r + 2$) and $\gamma_2 := (x_\rho, \dots, x_r, b, a)$ (length $\rho - r + 2$) are simple paths in $Y$ between distinct vertices of $M(Y)$ (as $V(P) \cap \{a, b\} = \varnothing$). If $\rho \ge 5$, then $\min(r + 2, \rho - r + 2) \le (\rho + 3)/2 < \rho$, contradicting $\rho(Y) = \rho$. If $\rho = 3$, then $r \in \{1, 2\}$: when $r = 1$, both $(x_1, b, a)$ and $(x_1, x_2, x_3)$ are length-$2$ paths in $L_{x_0} = Y - x_0$ between vertices of $U = V_\delta(L_{x_0})$, giving $x_1 a, x_1 x_3 \in E(D_{L_{x_0}})$ with $a \ne x_3$ (as $a \in T_P(Y)$), contradicting that $D_{L_{x_0}}$ is a matching; symmetrically $r = 2$ gives $x_2 a, x_2 x_0 \in E(D_{L_{x_3}})$, contradiction.
     Therefore $E(K[W]) = \varnothing$, which forces $D_* \ge 2$.

3. **Proof of Part 2 (Residual-endpoint minimizing witness):**
   Choose $(X_0, P) \in \mathscr{M}$, $u \in B_i(P; X_0)$, and $v \in W_P \setminus \{u\}$ achieving $\operatorname{dist}_{K_P}(u, v) = D_*$. If $v \in T_P(X_0)$, set $X := X_0$. Otherwise $v \in B_j(P; X_0)$ for some $0 \le j \le \rho$ (allowing $j = i$ when $k \ge 2$). Apply `(RB)` to $X_0$ at role $j$ with $B_j^- := B_j(P; X_0) \setminus \{v\}$; because $u \ne v$, $u$ remains in $B_i$ (if $j \ne i$) or in $B_j^-$ (if $j = i$) in every summand. Since $f(X_0) \ne 0$, `(RB)` yields $w \in T_P(X_0)$ such that $X := X_0 - x_j v + x_j w \in \operatorname{supp}(g_{K_P}) \subseteq \operatorname{supp}(f)$. In $X$, $M(X) = \{x_0, x_\rho\} \sqcup ((T_P(X_0) \setminus \{w\}) \cup \{v\})$ and $\{x_1, \dots, x_{\rho - 1}\} \subseteq L(X)$, so $P$ remains a shortest $\rho$-bridge of $X$, whence $(X, P) \in \mathscr{M}$ with the **exact same** complement $K_P$, $u \in B_i(P; X)$, $v \in T_P(X)$, and $\operatorname{dist}_{K_P}(u, v) = D_*$.

4. **Proof of Parts 3 & 4 (No internal switch and 3-term card equation):**
   Let $(X, P) \in \mathscr{M}$, $u \in B_i(P)$, $v \in T_P$ satisfy $\operatorname{dist}_{K_P}(u, v) = D_*$, and let $Q_0 = (v, y, z_2, \dots, z_{D_* - 1}, u)$ be a shortest $v$–$u$ path in $K_P$. By Part 1 ($E(K_P[W_P]) = \varnothing$), $y \in N_{K_P}(v) \subseteq V(K_P) \setminus W_P = V_{\delta + 1}(K_P)$, so $y \notin W_P$ (in particular $y \ne u, v$ and $y$ has no edge to $V(P)$).
   Suppose for contradiction that some $s \in T_P \setminus \{v\}$ satisfies $X' := X - vy + vs \in \operatorname{supp}(f)$ (note $vs \notin E(X)$ since $M(X)$ is independent). Because $\{v, y, s\} \subseteq V(K_P)$ is disjoint from $V(P) \cup A(P)$:
   - $M(X') = (M(X) \setminus \{s\}) \sqcup \{y\}$ still contains $x_0$ and $x_\rho$, $\{x_1, \dots, x_{\rho - 1}\} \subseteq L(X')$, and all edges of $P$ and all edges between $V(P)$ and $A(P)$ are untouched; since $\rho(X') = \rho$, $P$ remains a shortest $\rho$-bridge of $X'$, so **$(X', P) \in \mathscr{M}$**;
   - in the new marked complement $K'_P := X' - V(P) = K_P - vy + vs$, we have $A(P; X') = A(P; X) \ni u$, $W'_P = (W_P \setminus \{s\}) \sqcup \{y\}$, and $T'_P = (T_P \setminus \{s\}) \sqcup \{y\} \ni y$, so $u \in A(P; X')$ and $y \in W'_P \setminus \{u\}$;
   - the subpath $Q_0 - v = (y, z_2, \dots, z_{D_* - 1}, u)$ avoids $v$ and hence lies wholly inside $K_P - vy \subseteq K'_P$, giving
     $$
     \operatorname{dist}_{K'_P}(u, y) \le D_* - 1 < D_*,
     $$
     contradicting (1)! Thus $f(X - vy + vs) = 0$ for every $s \in T_P \setminus \{v\}$.

   Now inspect the $(m - 1)$-edge card $Z := X - vy$. In $Z$, $v$ is the unique vertex of degree $\delta - 1$, $V_\delta(Z) = \{y\} \sqcup (T_P \setminus \{v\}) \sqcup \{x_0, x_\rho\}$, and all other vertices have degree $\delta + 1$; moreover $v s' \notin E(X)$ for every $s' \in M(X) \setminus \{v\}$ by independence of $M(X)$. Hence every completion $Y \supset Z$ in $\operatorname{supp}(f)$ has the form $Z + v s'$ with $s' \in \{y\} \sqcup (T_P \setminus \{v\}) \sqcup \{x_0, x_\rho\}$. Since all terms $s' \in T_P \setminus \{v\}$ vanish, `(SK1)` reduces verbatim to (2): $f(X) + f(Z + v x_0) + f(Z + v x_\rho) = 0$. Finally, under `(ERC)`, $|\mathcal{L}(G)| = |\mathcal{L}(H)|$ gives $f(Y) \in \{0, \pm c\}$ ($c := |\mathcal{L}(G)|^{-1} > 0$), and since $\pm c \pm c \pm c \ne 0$, exactly one of $f(Z + v x_0), f(Z + v x_\rho)$ is nonzero and equals $-f(X)$. $\square$

---

### Step 2. Proof of Theorem 2 (Vacancy Locking, Theorem B, and Corollary 2.3)

#### 2.1. Proof of Part 1 (Lemma B1 — Abstract Vacancy Locking)
Let $g \not\equiv 0$ on $\mathcal{P}(W; n, k, t)$ satisfy `(RB)` and `(NTR)` for $H = (W, E_H)$, and let $C$ be a connected component of $H$. For any $\pi = (B_0, \dots, B_{n-1}; T)$, any $x \in B_i$, and any $w \in T$, write $\pi[x \leftrightarrow w]$ for the partition replacing $B_i$ by $(B_i \setminus \{x\}) \cup \{w\}$ and $T$ by $(T \setminus \{w\}) \cup \{x\}$.

- **Step 2.1a (Forced edge-vacancy swap):** Suppose $\pi \in \operatorname{supp}(g)$ has $a \in T(\pi)$ and $ab \in E(H)$. By `(NTR)`, $b \notin T(\pi)$, so $b \in B_i$ for a unique $i$. Applying `(RB)` at role $i$ with $B_i^- := B_i \setminus \{b\}$ yields
  $$
  g(\pi) + \sum_{w \in T(\pi)} g\big(\pi[b \leftrightarrow w]\big) = 0.
  $$
  For every $w \in T(\pi) \setminus \{a\}$, the residual set of $\pi[b \leftrightarrow w]$ is $(T(\pi) \setminus \{w\}) \cup \{b\} \supseteq \{a, b\}$, so $g(\pi[b \leftrightarrow w]) = 0$ by `(NTR)`. Hence only $w = a$ survives, forcing
  $$
  g\big(\pi[b \leftrightarrow a]\big) = -g(\pi) \ne 0. \tag{10}
  $$

- **Step 2.1b (At most one residual vertex in $C$):** Suppose for contradiction $|C \cap T(\pi)| \ge 2$ for some $\pi \in \operatorname{supp}(g)$. Pick $a, a' \in C \cap T(\pi)$ minimizing $L := \operatorname{dist}_H(a, a')$. By `(NTR)`, $L \ge 2$. Let $(a = u_0, u_1, \dots, u_L = a')$ be a shortest path in $H$; by minimality of $L$, $u_1, \dots, u_{L-1} \notin T(\pi)$. Starting from $\pi^{(0)} := \pi$, inductively for $r = 1, \dots, L - 1$, in $\pi^{(r-1)} \in \operatorname{supp}(g)$ we have $u_{r-1} \in T(\pi^{(r-1)})$ and $u_{r-1} u_r \in E(H)$, while $a' = u_L \in T(\pi^{(r-1)})$ (never removed, as $u_L \notin \{u_0, \dots, u_{L-1}\}$); applying (10) produces $\pi^{(r)} := \pi^{(r-1)}[u_r \leftrightarrow u_{r-1}] \in \operatorname{supp}(g)$ with $u_r, u_L \in T(\pi^{(r)})$. At $r = L - 1$, $\pi^{(L-1)} \in \operatorname{supp}(g)$ has both $u_{L-1}, u_L \in T(\pi^{(L-1)})$ with $u_{L-1} u_L \in E(H)$, contradicting `(NTR)`. Thus $|C \cap T(\pi)| \le 1$ for **every** $\pi \in \operatorname{supp}(g)$.

- **Step 2.1c (Universal swap with the unique vacancy, distinct blocks, and full alternating $\operatorname{Sym}(C)$ action):**
  First note that every $v \in C$ belongs to $T(\pi_0)$ for some $\pi_0 \in \operatorname{supp}(g)$ by universal $T$-coverage (pick any $\pi \in \operatorname{supp}(g)$; if $v \in B_i$, `(RB)` at role $i$ with $B_i \setminus \{v\}$ yields a supported partition placing $v$ into $T$). Now fix any $\pi_0 \in \operatorname{supp}(g)$ with $C \cap T(\pi_0) = \{v\}$.
  - For **any** $x \in C \setminus \{v\}$ (lying in some block $B_i$), apply `(RB)` at role $i$ with $B_i^- := B_i \setminus \{x\}$: for every $w \in T(\pi_0) \setminus \{v\}$, the residual set of $\pi_0[x \leftrightarrow w]$ contains $\{v, x\} \subseteq C$ of size $2$, contradicting Step 2.1b! Hence only $w = v$ survives, giving
    $$
    g\big(\pi_0[x \leftrightarrow v]\big) = -g(\pi_0) \qquad \forall\, x \in C \setminus \{v\}. \tag{11}
    $$
  - *No two vertices of $C$ share a block:* Suppose for contradiction distinct $x, y \in C \setminus \{v\}$ lie in the same block $B_i$ of $\pi_0$. Apply (11) three times in succession:
    1. $\pi_1 := \pi_0[x \leftrightarrow v]$ ($B_i$ replaces $x$ by $v$, unique vacancy becomes $x$, value $-g(\pi_0)$);
    2. $\pi_2 := \pi_1[y \leftrightarrow x]$ ($B_i$ replaces $y$ by $x$, unique vacancy becomes $y$, value $+g(\pi_0)$);
    3. $\pi_3 := \pi_2[v \leftrightarrow y]$ ($B_i$ replaces $v$ by $y$, unique vacancy returns to $v$, value $-g(\pi_0)$).
    Because blocks are unordered $k$-sets, $B_i(\pi_3) = (B_i \setminus \{x, y\}) \cup \{x, y\} = B_i$ and every other block and $T$ are unchanged, so $\pi_3 = \pi_0$ — forcing $g(\pi_0) = -g(\pi_0)$, contradicting $g(\pi_0) \ne 0$! Thus the $|C| - 1$ elements of $C \setminus \{v\}$ occupy $|C| - 1$ pairwise distinct blocks $B_{i_1}, \dots, B_{i_{|C|-1}}$, forcing $|C| \le n + 1$.
  - *Full alternating $\operatorname{Sym}(C)$ action:* For any partition $\pi = \sigma \cdot \pi_0 \in \operatorname{supp}(g)$ ($\sigma \in \operatorname{Sym}(C)$) with unique vacancy $u = \sigma(v)$, (11) gives $g((u\; x) \cdot \pi) = -g(\pi)$ for every $x \in C \setminus \{u\}$; and for any distinct $x, y \in C \setminus \{u\}$, the three-step composition $(y\; u)(x\; y)(u\; x) = (x\; y)$ applies (11) three times via supported intermediate partitions, giving $g((x\; y) \cdot \pi) = -g(\pi)$. Since transpositions generate $\operatorname{Sym}(C)$, induction on transposition length yields $g(\sigma \cdot \pi_0) = \operatorname{sgn}(\sigma) g(\pi_0)$ for every $\sigma \in \operatorname{Sym}(C)$. $\square$

---

#### 2.2. Proof of Part 2 (Theorem B: $R_y \ne \varnothing$ at $\mu_\rho = 1$) and Corollary 2.3

Assume `(ERC)` with $\mu_\rho(G) = \mu_\rho(H) = 1$. By `UNIQUE_BRIDGE_CONNECTEDNESS_AND_SURGERY_ERC.md` Theorem 1.1, **every** marked complement $(Y, P_Y) \in \mathscr{M}$ satisfies universal boundary separation:
$$
\operatorname{dist}_{K_{P_Y}}(a, b) \ge \rho \qquad \forall\, a \ne b \in W_{P_Y}. \tag{SEP}
$$
In particular, $D_* \ge \rho$.

##### Step 2.2a: Classification of the new unique shortest bridge after an endpoint switch
Let $(X, P) \in \mathscr{M}$ ($K := K_P$, $W := W_P$, $T := T_P$, $B_j := B_j(P)$) be any minimizing witness with $u \in B_i$, $v \in T$, $\operatorname{dist}_K(u, v) = D_*$, and first edge $vy$ on a shortest $v$–$u$ path in $K$. Set $Z := X - vy$, and suppose $X' := Z + v x_0 \in \operatorname{supp}(f)$ (the case $Z + v x_\rho \in \operatorname{supp}(f)$ is identical upon reversing $P$). Notice that
$$
M(X') = \big(M(X) \setminus \{x_0\}\big) \sqcup \{y\} = \{x_\rho, y\} \sqcup T, \qquad L(X') = \big(L(X) \setminus \{y\}\big) \sqcup \{x_0\}.
$$
Let $Q$ be the unique shortest $\rho$-bridge of $X'$.
1. **$x_0 \notin V(Q)$ (hence $Q \subseteq Z$):** For every $m \in M(X')$, verify $\operatorname{dist}_Z(x_0, m) \ge \rho$:
   - if $m \in M(X) \setminus \{x_0, v\}$, then $\operatorname{dist}_Z(x_0, m) \ge \operatorname{dist}_X(x_0, m) \ge \rho$;
   - if $m = v$, then $v \in T$ implies $v \ne x_\rho$, so $\mu_\rho(X) = 1$ gives $\operatorname{dist}_Z(x_0, v) \ge \operatorname{dist}_X(x_0, v) \ge \rho + 1$;
   - if $m = y$, any $x_0$–$y$ path in $Z$ of length $\le \rho - 1$ would extend via $yv \in E(X)$ to a walk (hence simple path) from $x_0$ to $v$ in $X$ of length $\le \rho$, contradicting $\operatorname{dist}_X(x_0, v) \ge \rho + 1$.
   Now $x_0 \in L(X')$ cannot be an endpoint of $Q$. If $Q$ used the edge $v x_0$, then since $v \in M(X')$, $v$ would be an endpoint of $Q$ and $Q - v$ would be a path in $Z$ of length $\rho - 1$ from $x_0$ to the other endpoint $m \in M(X') \setminus \{v\}$, contradicting $\operatorname{dist}_Z(x_0, m) \ge \rho$. If $x_0$ were an internal vertex of $Q$ without using $v x_0$, then $Q \subseteq Z$ would split at $x_0$ into two paths in $Z$ to the two endpoints of $Q$, forcing $|E(Q)| \ge \rho + \rho = 2\rho > \rho$, impossible. Thus $x_0 \notin V(Q)$ and $Q \subseteq Z$.
2. **$y$ is an endpoint of $Q$, and the other endpoint $m^*$ lies in $(T \setminus \{v\}) \sqcup \{x_\rho\}$:** If $y$ were not an endpoint of $Q$, then $Q \subseteq Z \subset X$ would join two vertices of $M(X') \setminus \{y\} = M(X) \setminus \{x_0\}$ with internal vertices in $L(X') \setminus \{x_0\} \subset L(X)$, giving a shortest $\rho$-bridge of $X$ distinct from $P$, contradicting $\mu_\rho(X) = 1$. Also $m^* \ne v$: otherwise $Q + vy$ would be a $(\rho + 1)$-cycle in $X$, contradicting $\operatorname{girth}(X) \ge \rho + 2$.
3. **Exact dichotomy for $Q$:**
   - *If $V(Q) \subseteq V(K)$:* then $Q \subseteq K - vy$ joins $y$ to $m^* \in T \setminus \{v\}$. Since $v, m^* \in T \subset M(X)$ and $\mu_\rho(X) = 1$, $\operatorname{dist}_K(v, m^*) \ge \rho + 1$, so $\operatorname{dist}_{K - vy}(y, m^*) \ge \rho$; hence $\operatorname{dist}_{K - vy}(y, m^*) = \rho$, i.e. $m^* \in R_y$. Conversely, every $t \in R_y$ yields at least one shortest $\rho$-bridge of $X'$ from $y$ to $t$ inside $K - vy$ (any shortest $y$–$t$ path in $K - vy$ has length $\rho = \rho(X')$, hence all internal vertices lie in $L(X')$).
   - *If $Q$ meets $V(P) \setminus \{x_0\}$:* let $x_r$ ($1 \le r \le \rho$) be the first vertex of $V(P)$ along $Q$ starting from $y$, preceded by $w \in B_r \subseteq W \setminus \{v\}$. The prefix $Q[y \to w]$ lies in $K - vy$, so by `(SEP)` its length is at least $\operatorname{dist}_{K - vy}(y, w) \ge \operatorname{dist}_K(v, w) - 1 \ge \rho - 1$. Adding the edge $w x_r$ already uses $\ge \rho = |E(Q)|$ edges! Hence equality holds throughout: $Q[y \to w]$ has exact length $\rho - 1$ (so $w \in A_y \cap B_r$), and $Q$ must terminate immediately at $x_r \in M(X') \cap (V(P) \setminus \{x_0\}) = \{x_\rho\}$, forcing $r = \rho$, $m^* = x_\rho$, $w \in A_y \cap B_\rho$, and $Q = Q[y \to w] + w x_\rho$. Conversely, every $w \in A_y \cap B_\rho$ yields at least one shortest $\rho$-bridge of $X'$ from $y$ to $x_\rho$ via a shortest length-$(\rho - 1)$ path from $y$ to $w$ in $K - vy$ followed by $w x_\rho$.

   Since $\mu_\rho(X') = 1$ (exactly one shortest $\rho$-bridge in $X'$), the two possibilities are mutually exclusive:
   - if $R_y \ne \varnothing$, then $|R_y| = 1$, $A_y \cap B_\rho = \varnothing$, and $Q \subseteq K - vy$ is unique and vertex-disjoint from $P$ and $v$;
   - if $R_y = \varnothing$, then $|A_y \cap B_\rho| = 1$ (and $D_* \le \operatorname{dist}_K(v, w) = \rho$, forcing **$D_* = \rho$**).

##### Step 2.2b: Assuming $R_y = \varnothing$, prove exact alternating occupancy of $A_y$
Now suppose for contradiction that **$R_y = \varnothing$** at our minimizing witness $(X, P)$. As just observed, $D_* = \rho$.
For each $j \in \mathbb{Z}/n\mathbb{Z}$, set $m_j := |A_y \cap B_j| \ge 0$ and $b_j := \mathbf{1}_{\{m_j \ge 1\}} \in \{0, 1\}$.
For each rotation $r \in \mathbb{Z}/n\mathbb{Z}$, let $X^{(r)} \in \operatorname{supp}(\tilde{g}_K)$ be the graph obtained from $X$ by applying `(ROT)` $r$ times, so that $x_0, x_1, \dots, x_{\rho - 1}, x_\rho$ attach to $B_r, B_{r+1}, \dots, B_{r-2}, B_{r-1}$ (indices mod $n$) while $K, T, v, y, A_y$, and $R_y = \varnothing$ are unchanged. Because $u \in B_i$ stays attached to $P$ in $X^{(r)}$, $(X^{(r)}, P)$ remains a minimizing witness for $D_* = \rho$ with first edge $vy$. By Theorem 1.3, at least one (in fact exactly one) of $X^{(r)} - vy + v x_0$ and $X^{(r)} - vy + v x_\rho$ lies in $\operatorname{supp}(f)$.

- **Post-switch exclusion of the inside neighbor ($b_{r - 2} = 0$ when $x_\rho$ survives):**
  Suppose $X' := X^{(r)} - vy + v x_0 \in \operatorname{supp}(f)$; relabel indices so $r = 0$ (thus $B_0, \dots, B_\rho$ attach to $x_0, \dots, x_\rho$). By Step 2.2a, $m_\rho = |A_y \cap B_\rho| = 1$, say $A_y \cap B_\rho = \{w\}$, and the unique shortest $\rho$-bridge of $X'$ is $Q = (y = q_0, q_1, \dots, q_{\rho - 1} = w, q_\rho = x_\rho)$. Put $K_1 := X' - V(Q)$ and $W_1 := V_\delta(K_1)$.
  - *Verify $V(Q) \cap W = \{w\}$ and $x_{\rho - 1} \in W_1$:* For every $1 \le s \le \rho - 2$, $q_s \notin W$ (otherwise $(v, y = q_0, \dots, q_s)$ is a path in $K$ from $v \in W$ to $q_s \in W \setminus \{v\}$ of length $s + 1 \le \rho - 1$, contradicting `(SEP)` in $K$). Also $q_0 = y \notin W$ and $q_\rho = x_\rho \notin W$. Hence $V(Q) \cap W = \{w\} \subset B_\rho$. Consequently $N_{X'}(x_{\rho - 1}) = \{x_{\rho - 2}, x_\rho\} \sqcup B_{\rho - 1}$ meets $V(Q)$ **only** in $\{x_\rho\}$ (as $B_{\rho - 1} \cap B_\rho = \varnothing$), so $d_{K_1}(x_{\rho - 1}) = (\delta + 1) - 1 = \delta$, i.e. **$x_{\rho - 1} \in W_1$** (specifically in the attachment block $B'_\rho$ of $Q$ at $q_\rho = x_\rho$).
  - *Verify $A_y \cap B_{\rho - 1} = \varnothing$:* Suppose for contradiction there exists $w' \in A_y \cap B_{\rho - 1}$. Let $R = (y = r_0, r_1, \dots, r_{\rho - 1} = w')$ be a shortest path of length $\rho - 1$ from $y$ to $w'$ in $K - vy$. Since $r_0 = y \in V(Q)$ and $r_{\rho - 1} = w' \in B_{\rho - 1} \implies r_{\rho - 1} \notin V(Q)$, let $a \in \{0, 1, \dots, \rho - 2\}$ be the **largest** index with $r_a \in V(Q)$, and put $z := r_{a + 1} \in V(K) \setminus V(Q) \subset V(K_1)$.
    - Check $z \in W_1$: $z \ne y$ (since $z \notin V(Q)$), and $z \notin T$ (note $v \notin V(R)$ because $R \subset K - vy$ has length $\rho - 1$ while $\operatorname{girth}(X) \ge \rho + 2$ forbids a $y$–$v$ path of length $\le \rho$ in $K - vy$, so $z \ne v$ and if $a + 1 < \rho - 1$ then $(v, y, r_1, \dots, r_{a+1} = z)$ is a simple path of length $a + 2 \le \rho - 1$, violating `(SEP)` in $K$; if $a + 1 = \rho - 1$ then $z = w' \in B_{\rho - 1}$, disjoint from $T$). Thus $z \in L(X')$ ($d_{X'}(z) = \delta + 1$). Because $z$ is adjacent to $r_a \in V(Q)$ in $X'$ and the exterior neighborhoods of the shortest $\rho$-bridge $Q$ in $X'$ are pairwise disjoint (`RECTANGULAR_MINBRIDGE_FIBERS_ERC.md` Theorem 2), $z$ has **exactly one** neighbor in $V(Q)$, so $d_{K_1}(z) = \delta$, i.e., **$z \in W_1$**.
    - Check $z \ne x_{\rho - 1}$: $z \in V(K)$ whereas $x_{\rho - 1} \in V(P)$, disjoint!
    - The suffix $(z = r_{a+1}, \dots, r_{\rho - 1} = w')$ avoids $V(Q)$ (by maximality of $a$), and appending the edge $w' x_{\rho - 1} \in E(K_1)$ gives a simple $z$–$x_{\rho - 1}$ path in $K_1$ of length
      $$
      \big((\rho - 1) - (a + 1)\big) + 1 = \rho - 1 - a \le \rho - 1,
      $$
      contradicting `(SEP)` in $K_1$!
    Thus $A_y \cap B_{\rho - 1} = \varnothing$, i.e. $b_{r - 2} = 0$!

- **Symmetric condition & forced alternation:**
  Symmetrically (reversing $P$), whenever $X^{(r)} - vy + v x_\rho \in \operatorname{supp}(f)$, we get $m_r = 1$ and $b_{r + 1} = 0$. Therefore, for **every** $r \in \mathbb{Z}/n\mathbb{Z}$, at least one of the following holds:
  $$
  \text{(L)}\quad m_{r-1} = 1 \text{ and } b_{r-2} = 0, \qquad\text{or}\qquad \text{(R)}\quad m_r = 1 \text{ and } b_{r+1} = 0. \tag{12}
  $$
  From (12):
  1. $b$ contains at least one $0$ (at $r = 0$, either $b_{-2} = 0$ or $b_1 = 0$);
  2. $b$ has no `00` (at every $r$, either $b_{r-1} = 1$ or $b_r = 1$);
  3. whenever $b_{r-1} = 0$ and $b_r = 1$, (L) fails at $r$, so (R) holds at $r$, forcing $b_{r+1} = 0$ **and** $m_r = 1$!
  Starting from any $0$ (say $b_0 = 0$) and stepping around the even cycle $\mathbb{Z}/n\mathbb{Z}$ inductively forces $b_{2s} = 0$ and $m_{2s+1} = 1$ for all $s \in \mathbb{Z}/(n/2)\mathbb{Z}$. Rotating $X$ by at most $1$ step so that $b_0 = 0$ and $b_\rho = 1$, we have:
  $$
  m_j = |A_y \cap B_j| = \begin{cases} 1 & \text{if } j \text{ is odd } (j \in \{1, 3, \dots, \rho\}), \\ 0 & \text{if } j \text{ is even } (j \in \{0, 2, \dots, \rho - 1\}). \end{cases} \tag{13}
  $$

##### Step 2.2c: Vacancy locking makes the component $C_v$ of $\Lambda_K$ exact
Let $C_v$ be the connected component of $\Lambda_K = (W, E_\rho)$ containing $v \in T$. Since $\mu_\rho \equiv 1$, $\Lambda_K$ satisfies `(NTR)` on $\tilde{g}_K$ (any edge of $\Lambda_K$ inside $T'(Y)$ yields a second shortest $\rho$-bridge of $Y$ inside $K$). For every $w \in A_y$, $\operatorname{dist}_K(v, w) \le 1 + (\rho - 1) = \rho$, so `(SEP)` forces $\operatorname{dist}_K(v, w) = \rho$, i.e. $vw \in E(\Lambda_K)$; thus $\{v\} \cup A_y \subseteq C_v$.

We claim **$C_v = \{v\} \cup A_y$** (hence $|C_v| = 1 + n/2$). Suppose for contradiction there exists $w^* \in C_v \setminus (\{v\} \cup A_y)$. By Lemma B1 (Part 1) applied to $C_v$ at $X$, $w^*$ occupies an attachment block $B_{j^*}$ distinct from the $n/2$ odd blocks occupied by $A_y$; hence $j^*$ is **even**. Since $n = \rho + 1 \ge 4$, $|A_y| = n/2 \ge 2$; pick two distinct witnesses $w_1 \in A_y \cap B_{j_1}$ and $w_2 \in A_y \cap B_{j_2}$ ($j_1, j_2$ distinct odd indices). By Lemma B1, swapping $w^* \leftrightarrow w_1$ (keeping $v \in T$, $T$, and all other blocks fixed) yields $\tilde{X} := (w^*\; w_1) \cdot X \in \operatorname{supp}(\tilde{g}_K)$. In $\tilde{X}$:
- $K, T, v, y, A_y$, and $R_y = \varnothing$ are completely unchanged;
- $w_1 \in A_y$ remains attached to $P$ (now in block $B_{j^*}$) with $\operatorname{dist}_K(v, w_1) = \rho = D_*$ and first edge $vy$, so $(\tilde{X}, P)$ is still a minimizing witness for $D_* = \rho$ with $R_y = \varnothing$!
Therefore Step 2.2b applies to $\tilde{X}$, forcing the blocks of $\tilde{X}$ meeting $A_y$ to lie in a single parity class mod $2$. Yet in $\tilde{X}$, $w_1 \in A_y$ lies in the **even** block $B_{j^*}$ while $w_2 \in A_y$ remains in the **odd** block $B_{j_2}$, contradiction! Thus $C_v = \{v\} \cup A_y$, and $C_v \setminus \{v\}$ occupies **precisely one parity class** of the blocks of $P$.

##### Step 2.2d: Post-teleportation parity contradiction
Keep $X$ oriented as in (13), so $b_0 = 0$ and $b_\rho = 1$. Since $A_y \cap B_0 = \varnothing$, Step 2.2a forbids $Z + v x_\rho \in \operatorname{supp}(f)$, so $X' := X - vy + v x_0 \in \operatorname{supp}(f)$ with unique shortest $\rho$-bridge $Q = (y = q_0, q_1, \dots, q_{\rho - 1} = w, q_\rho = x_\rho)$ ($w \in A_y \cap B_\rho$). Put $K_1 := X' - V(Q)$, $W_1 := V_\delta(K_1)$, attachment blocks $B'_s := N_{X'}(q_s) \setminus V(Q)$ ($0 \le s \le \rho$), and residual set $T'_Q := M(X') \setminus \{y, x_\rho\}$.

1. **$T'_Q = T$:** Immediate from $M(X') = \{x_\rho, y\} \sqcup T$.
2. **$(v, x_{\rho - 1})$ with first edge $v x_0$ is a minimizing witness in $(X', Q)$:** We already verified $x_{\rho - 1} \in B'_\rho$ (Step 2.2b), $v \in T = T'_Q$, and $V(Q) \cap \{v, x_0, x_1, \dots, x_{\rho - 1}\} = \varnothing$ (since $v \notin V(Q)$ and $V(Q) \cap V(P) = \{x_\rho\}$). Thus $P_1 := (v, x_0, x_1, \dots, x_{\rho - 1})$ is a simple path of length $\rho$ in $K_1$ from $v \in T'_Q$ to $x_{\rho - 1} \in B'_\rho$; by `(SEP)` in $K_1$, $\operatorname{dist}_{K_1}(v, x_{\rho - 1}) = \rho = D_*$.
3. **$R_{x_0}(K_1) := \{t \in T'_Q \setminus \{v\} : \operatorname{dist}_{K_1 - v x_0}(x_0, t) = \rho\} = \varnothing$:** Observe that
   $$
   K_1 - v x_0 = (X' - V(Q)) - v x_0 = (X - vy) - V(Q) \subseteq X!
   $$
   For every $t \in T'_Q \setminus \{v\} = T \setminus \{v\} \subset M(X) \setminus \{x_0, x_\rho\}$, because $P$ is the unique shortest $\rho$-bridge of $X$, we have $\operatorname{dist}_X(x_0, t) \ge \rho + 1$. Hence $\operatorname{dist}_{K_1 - v x_0}(x_0, t) \ge \operatorname{dist}_X(x_0, t) \ge \rho + 1 > \rho$, proving **$R_{x_0}(K_1) = \varnothing$**!
4. **Forbidden parity class in $(X', Q)$:** Applying Steps 2.2b–2.2c to the minimizing witness $(X', Q, K_1, v, x_{\rho - 1})$ with first edge $v x_0$ and $R_{x_0}(K_1) = \varnothing$, the connected component $C'_v$ of $\Lambda_{K_1} = (W_1, E_\rho(K_1))$ containing $v$ occupies **exactly one parity class** of the attachment blocks $B'_0, B'_1, \dots, B'_\rho$ of $Q$. Because $\operatorname{dist}_{K_1}(v, x_{\rho - 1}) = \rho$, we have $x_{\rho - 1} \in C'_v \cap B'_\rho$. Since $\rho$ is **odd**, $C'_v \setminus \{v\}$ occupies only the **odd-indexed** blocks $B'_1, B'_3, \dots, B'_\rho$, and therefore
   $$
   C'_v \cap B'_0 = \varnothing \qquad (0 \text{ is even!}). \tag{14}
   $$
5. **Constructing $z \in C'_v \cap B'_0$ from $w' \in A_y \cap B_{\rho - 2}$:** Since $\rho \ge 3$ is odd, $\rho - 2 \ge 1$ is odd; by (13), there is a witness $w' \in A_y \cap B_{\rho - 2}$. Let $R' = (y = r'_0, r'_1, \dots, r'_{\rho - 1} = w')$ be a shortest path of length $\rho - 1$ from $y$ to $w'$ in $K - vy$. Since $V(Q) \cap W = \{w\} \subset B_\rho$ and $B_{\rho - 2} \cap B_\rho = \varnothing$, we have $w' \notin V(Q)$, while $r'_0 = y \in V(Q)$. Let $a \in \{0, 1, \dots, \rho - 2\}$ be the **largest** index with $r'_a \in V(Q)$, and set $z := r'_{a + 1} \in V(K) \setminus V(Q) \subset V(K_1)$.
   - By the exact same check as in Step 2.2b ($z \ne y$; $v \notin V(R')$ by $\operatorname{girth}(X) \ge \rho + 2$, so $z \ne v$ and $z \notin T$ by `(SEP)` in $K$ if $a + 1 < \rho - 1$ and by $B_{\rho - 2} \cap T = \varnothing$ if $a + 1 = \rho - 1$; and unique neighbor $r'_a$ on $Q$), we have **$z \in W_1$**, with $z \ne x_{\rho - 1}$ (as $V(K) \cap V(P) = \varnothing$).
   - Because $\{r'_{a+1}, \dots, r'_{\rho - 1}\} \subseteq V(K) \setminus V(Q)$ and $\{x_{\rho - 2}, x_{\rho - 1}\} \subseteq V(P) \setminus \{x_\rho\} = V(P) \setminus V(Q)$ (note $\rho - 2 \ge 1$ even at $\rho = 3$), the walk
     $$
     \Gamma := (z = r'_{a + 1}, r'_{a + 2}, \dots, r'_{\rho - 1} = w',\; x_{\rho - 2},\; x_{\rho - 1})
     $$
     is a simple path in $K_1$ from $z \in W_1$ to $x_{\rho - 1} \in W_1 \setminus \{z\}$ of length
     $$
     |E(\Gamma)| = \big((\rho - 1) - (a + 1)\big) + 2 = \rho - a.
     $$
   - By `(SEP)` in $K_1$, $\rho \le \operatorname{dist}_{K_1}(z, x_{\rho - 1}) \le \rho - a$, which forces **$a = 0$** AND **$\operatorname{dist}_{K_1}(z, x_{\rho - 1}) = \rho$**!
   - Since $a = 0$, $z$ is adjacent to $r'_0 = y = q_0$, so **$z \in B'_0$**; since $\operatorname{dist}_{K_1}(z, x_{\rho - 1}) = \rho$ and $x_{\rho - 1} \in C'_v$, we have **$z \in C'_v$**!
   Thus $z \in C'_v \cap B'_0$, contradicting (14)! Therefore $R_y \ne \varnothing$, proving Theorem 2 Part 2.

##### Step 2.2e: Proof of Corollary 2.3
By Theorem 1.4, $Z = X - vy$ has a unique opposite-sign completion, say $X' = Z + v x_0 \in \operatorname{supp}(f)$ (up to reversing $P$). By Theorem 2 Part 2, $R_y \ne \varnothing$, so Step 2.2a forces $|R_y| = 1$ ($R_y = \{t^*\}$), $A_y \cap B_\rho(P) = \varnothing$, and a unique shortest $\rho$-bridge $Q = (y, \dots, t^*)$ of $X'$ inside $K - vy$, automatically vertex-disjoint from $P$ and avoiding $v$ (as $v \in M(X') \setminus \{y, t^*\}$). In $X = Z + vy$, $(v, y, \dots, t^*)$ is a $(\delta, \delta+1)$-bridge path of length $\rho + 1$; in $X' = Z + v x_0$, $(v, x_0, x_1, \dots, x_\rho)$ is a $(\delta, \delta+1)$-bridge path of length $\rho + 1$. Finally, if two cyclically consecutive blocks $B_{r-1}, B_r$ of $P$ both met $A_y$, then in the rotation $X^{(r)} \in \operatorname{supp}(\tilde{g}_K)$ (where $B_r$ attaches to $x_0$ and $B_{r-1}$ attaches to $x_\rho$, while $R_y = \{t^*\}$ is unchanged), whichever endpoint $x_\rho$ or $x_0$ survived in the opposite-sign completion of $X^{(r)} - vy$ would lie at distance $\rho$ from $y$ alongside $Q = (y, \dots, t^*)$, contradicting $\mu_\rho = 1$. Hence $A_y$ meets an independent set of blocks on the $n$-cycle $\mathbb{Z}/n\mathbb{Z}$. $\square$

---

### Step 3. Proof of Theorem 3 (Unconditional $\mu_\rho$-Constancy, `(SEP-)`, `(M-GEN)`, and $C_-(K)$ Vacancy Cliques)

Assume `(ERC)` (all $\delta \ge 2$, odd $\rho \ge 3$, $q \ge \delta + 1$, arbitrary $\mu_\rho \ge 1$).

1. **Proof of Part 1 ($\mu_\rho(G) = \mu_\rho(H)$ and `(SEP-)`):**
   - *Kelly's Lemma edge-count check:* Put $h := (\rho - 1)/2 \ge 1$. By the proof of `REGIME1_Q3_CLOSURE_AND_DIHEDRAL_FIBERS_ERC.md` Theorem 2.2 (`(M-UB)`), the $q \ge \delta + 1 \ge 3$ radius-$h$ balls $B_h(u)$ ($u \in M(G)$) in $G$ are pairwise disjoint trees whose non-root vertices all lie in $L(G)$, with $|B_h(u) \setminus \{u\}| = \sum_{r=1}^h \delta^r \ge 2h = \rho - 1$. Hence $|L(G)| \ge q(\rho - 1) \ge 3(\rho - 1)$, so handshaking gives
     $$
     2m = \delta q + (\delta + 1)|L(G)| \ge 2 \cdot 3 + 3 \cdot 3(\rho - 1) = 9\rho - 3 \quad \Longrightarrow \quad m \ge \frac{9\rho - 3}{2} > \rho + 2 \qquad (\forall\, \rho \ge 3).
     $$
     For any $X \in \{G, H\}$ (both $\{\delta, \delta+1\}$-bidegreed with $\rho(X) = \rho$), an ordered simple $\rho$-edge path $P' = (v_0, \dots, v_\rho)$ in $X$ is a $(\delta, \delta+1)$-bridge path if and only if $d_X(v_0) = d_X(v_\rho) = \delta$ (internal vertices cannot have degree $\delta$, else two minimum vertices lie at distance $< \rho$). Since $\mathbf{1}_{\{d_X(v) = \delta\}} = \delta + 1 - d_X(v)$,
     $$
     2 \mu_\rho(X) = \sum_{(v_0, \dots, v_\rho)} \big(\delta + 1 - d_X(v_0)\big)\big(\delta + 1 - d_X(v_\rho)\big).
     $$
     Expanding the product expresses $2\mu_\rho(X)$ as a linear combination of counts of subgraphs of $X$ formed by a simple $\rho$-path plus at most one extra edge at $v_0$ and at most one extra edge at $v_\rho$ — every such subgraph has at most $\rho + 2 < m$ edges! By Kelly's Lemma, $\mathcal{ED}(G) = \mathcal{ED}(H)$ forces **$\mu_\rho(G) = \mu_\rho(H) =: \mu_\rho$**.
   - *Proof of `(SEP-)` ($\operatorname{dist}_K(a, b) \ge \rho - 1$):* Fix $(X, P) \in \mathscr{M}$ ($K = K_P, W = W_P$), and suppose for contradiction $\operatorname{dist}_K(a, b) \le \rho - 2$ for distinct $a, b \in W$.
     - If $a, b \in T_P$, then $\operatorname{dist}_X(a, b) \le \rho - 2 < \rho$, contradiction.
     - If $a, b \in A(P)$ (say $a \in B_i, b \in B_j$, allowing $i = j$), apply `(RB)` at role $i$ with $B_i^- := B_i \setminus \{a\}$ (keeping $b$ attached) to obtain $Y_0 \in \operatorname{supp}(\tilde{g}_K)$ with $a \in T'(Y_0)$ and $b \in B_j(Y_0)$.
     - Thus in all remaining cases some $Y_0 \in \operatorname{supp}(\tilde{g}_K)$ has one vertex residual (say $a \in T'(Y_0)$) and the other attached (say $b \in B_r(Y_0)$). Applying `(ROT)` $r$ times produces $Y_1 \in \operatorname{supp}(\tilde{g}_K)$ with $a \in T'(Y_1) \subset M(Y_1)$ and $b \in B_0(Y_1)$ (so $x_0 b \in E(Y_1)$). Prepending $x_0 b$ to a shortest $b$–$a$ path in $K$ yields a simple $x_0$–$a$ path in $Y_1$ of length $\le 1 + (\rho - 2) = \rho - 1 < \rho$, contradiction! Hence $\operatorname{dist}_K(a, b) \ge \rho - 1$.

2. **Proof of Part 2 (Exact decomposition (5) and period-2 law (6)):**
   Fix $Y = (B_0, \dots, B_\rho; T) \in \operatorname{supp}(\tilde{g}_K)$ ($M(Y) = \{x_0, x_\rho\} \sqcup T$). Let $Q \ne P$ be any shortest $\rho$-bridge of $Y$, with endpoints $m_1, m_2 \in M(Y)$.
   - *No $P \to K \to P$ excursion and no $K \to P \to K$ traversal:* If $Q$ ever leaves $V(P)$ via $x_i a$ ($a \in B_i$) and later re-enters $V(P)$ via $b x_j$ ($b \in B_j$), then simplicity of $Q$ forces $i \ne j$ (and hence $a \ne b$ since $B_i \cap B_j = \varnothing$), so by `(SEP-)` that excursion alone has length $1 + \operatorname{dist}_K(a, b) + 1 \ge \rho + 1 > \rho$, impossible! Similarly, if $Q$ starts at $m_1 \in T$, enters $V(P)$ via $a x_i$ ($a \in B_i$), exits $V(P)$ via $x_j b$ ($b \in B_j$), and reaches $m_2 \in T$, then by `(SEP-)` its prefix to $a$ has length $\ge \rho - 1$ and its suffix from $b$ has length $\ge \rho - 1$, giving $|E(Q)| \ge 2\rho > \rho$, impossible!
   - *Between $x_0$ and $x_\rho$:* By `MINSTAR_MATCHING_AND_ASYMPTOTIC_REGIME1_ERC.md` Theorem 1.2 (**Unique Shortest Bridges**), $P$ is the **only** shortest $\rho$-bridge between $x_0$ and $x_\rho$ (also directly: any $Q \ne P$ makes a $P \to K \to P$ excursion of length $\ge \rho + 1$ unless it goes directly $x_0 - a - \dots - b - x_\rho$, which has length $\ge 2 + (\rho - 1) = \rho + 1$ by `(SEP-)`). Contribution: **$1$**.
   - *Between $t_1, t_2 \in T$:* $Q$ cannot enter $V(P)$ (no $K \to P \to K$ traversal), so $Q \subseteq K$, and $Q$ cannot pass through any $w \in W \setminus \{t_1, t_2\}$ (else `(SEP-)` gives $|E(Q)| \ge 2(\rho - 1) > \rho$ since $\rho \ge 3$). By Unique Shortest Bridges (Theorem 1.2), each unordered pair $\{t_1, t_2\} \in \binom{T}{2}$ with $\operatorname{dist}_K(t_1, t_2) = \rho$ contributes **exactly $1$** bridge (and pairs at distance $> \rho$ contribute $0$). Contribution: **$e(\mathcal{B}_\rho^*(K)[T])$**.
   - *Between $t \in T$ and $x_0$ (and symmetrically $x_\rho$):* Let $x_r \in V(P)$ be the first vertex of $V(P)$ along $Q$ starting from $t$, preceded by $a \in B_r$. By `(SEP-)`, $|E(Q[t \to a])| \ge \rho - 1$, so adding $a x_r$ already accounts for $\ge \rho = |E(Q)|$ edges! Hence $Q$ terminates immediately at $x_r = x_0$ (so $r = 0$, $a \in B_0$) and $\operatorname{dist}_K(t, a) = \rho - 1$ (so $ta \in E(C_-(K))$). Conversely, every edge $ta \in E(C_-(K))$ with $t \in T, a \in B_0$ extends every shortest length-$(\rho - 1)$ $t$–$a$ path in $K$ via $a x_0$ to a shortest $\rho$-bridge between $t$ and $x_0$ in $Y$; by Unique Shortest Bridges (Theorem 1.2), there is a **unique** such path in $K$ and **at most one** $a \in B_0$ adjacent in $C_-(K)$ to a given $t \in T$! Thus the exact count of $T$–$x_0$ bridges is $c_0(Y) = e_{C_-(K)}(T, B_0)$, and symmetrically the exact count of $T$–$x_\rho$ bridges is $c_\rho(Y) = e_{C_-(K)}(T, B_\rho)$.

   Summing all four disjoint classes proves (5). Applying `(ROT)` $j$ times to $Y$ keeps $T$ (and hence $e(\mathcal{B}_\rho^*(K)[T])$) fixed while moving $(B_{j-1}, B_j)$ onto $(B_\rho, B_0)$, so by $\mu_\rho(G) = \mu_\rho(H) = \mu_\rho$,
   $$
   c_{j - 1}(Y) + c_j(Y) = \mu_\rho - 1 - e\big(\mathcal{B}_\rho^*(K)[T]\big) \qquad \forall\, j \in \mathbb{Z}/n\mathbb{Z}.
   $$
   Subtracting the equations at $j$ and $j + 1$ yields $c_{j + 1}(Y) = c_{j - 1}(Y)$, i.e. $c_{j + 2}(Y) = c_j(Y)$ for all $j \in \mathbb{Z}/n\mathbb{Z}$!

3. **Proof of Part 3 (Every connected component $C$ of $C_-(K)$ is a clique):**
   Let $C$ be any connected component of $C_-(K)$. If $|C| = 1$, $C = K_1$ is a clique. Assume $|C| \ge 2$. Since $\rho(Y) = \rho$ forbids two residual vertices at distance $\rho - 1$ in $K$, $C_-(K)$ satisfies `(NTR)` on $\tilde{g}_K$. By universal $T$-coverage, pick $v \in C$ and $Y_0 = (B_0, \dots, B_\rho; T_0) \in \operatorname{supp}(\tilde{g}_K)$ with $v \in T_0$. By Lemma B1 (Theorem 2 Part 1), $C \cap T_0 = \{v\}$, the $|C| - 1$ vertices of $C \setminus \{v\}$ occupy pairwise distinct blocks of $Y_0$ (so $|C| \le n + 1 = \rho + 2$), and $\sigma \cdot Y_0 \in \operatorname{supp}(\tilde{g}_K)$ for every $\sigma \in \operatorname{Sym}(C)$.

   Take any two distinct vertices $x, y \in C \setminus \{v\}$, lying in blocks $B_{i_1}, B_{i_2}$ ($i_1 \ne i_2$ in $\mathbb{Z}/n\mathbb{Z}$), and form $Y_1 := (x\; y) \cdot Y_0 \in \operatorname{supp}(\tilde{g}_K)$ (which fixes $T_0$ pointwise and only swaps $x \leftrightarrow y$ between $B_{i_1}$ and $B_{i_2}$). Because $C$ is a connected component of $C_-(K)$ and $C \cap T_0 = \{v\}$, neither $x$ nor $y$ has any $C_-(K)$-neighbor in $T_0 \setminus \{v\}$. Hence the difference vector $d_j := c_j(Y_1) - c_j(Y_0)$ ($j \in \mathbb{Z}/n\mathbb{Z}$) vanishes for all $j \notin \{i_1, i_2\}$ and satisfies
   $$
   d_{i_1} = \Delta, \qquad d_{i_2} = -\Delta, \qquad \text{where } \Delta := \mathbf{1}_{\{vy \in E(C_-(K))\}} - \mathbf{1}_{\{vx \in E(C_-(K))\}} \in \{-1, 0, +1\}.
   $$
   By (6) applied to both $Y_0$ and $Y_1$, $d$ is **period-2** on $\mathbb{Z}/n\mathbb{Z}$ ($n \ge 4$ even):
   - if $i_1 \equiv i_2 \pmod 2$, then period-2 forces $d_{i_1} = d_{i_2}$, i.e. $\Delta = -\Delta \implies \Delta = 0$;
   - if $i_1 \not\equiv i_2 \pmod 2$, then since $n/2 \ge 2$, there exists $i_3 \in \mathbb{Z}/n\mathbb{Z} \setminus \{i_1, i_2\}$ with $i_3 \equiv i_1 \pmod 2$, so period-2 forces $\Delta = d_{i_1} = d_{i_3} = 0$!
   Thus $\Delta = 0$ for all $x, y \in C \setminus \{v\}$, so every vertex of $C \setminus \{v\}$ has the same $C_-(K)$-adjacency to $v$. Since $C$ is connected of size $\ge 2$, $v$ has at least one neighbor in $C \setminus \{v\}$, and therefore $v$ is adjacent in $C_-(K)$ to **every** vertex of $C \setminus \{v\}$. Applying Lemma B1's forced swap $(v\; u) \cdot Y_0 \in \operatorname{supp}(\tilde{g}_K)$ places any other $u \in C \setminus \{v\}$ into $T$, and repeating the argument shows $u$ is adjacent to every vertex of $C \setminus \{u\}$. Hence $C \cong K_{|C|}$!

4. **Proof of Part 4 (Adjacent-block subdivided-$K_s$ rigidity):**
   Let $C \cong K_s$ ($s \ge 3$) be a component of $C_-(K)$ such that some $Y_0 \in \operatorname{supp}(\tilde{g}_K)$ with $C \cap T(Y_0) = \{v\}$ places elements of $C \setminus \{v\}$ in two cyclically adjacent blocks $B_r, B_{r + 1 \bmod n}$ (note: if $s > \frac{\rho + 3}{2}$, then $s - 1 > \frac{n}{2}$, so by pigeonhole on the $n$-cycle $\mathbb{Z}/n\mathbb{Z}$, $C \setminus \{v\}$ must occupy two cyclically adjacent blocks!). Applying `(ROT)` $r$ times moves those two blocks to $B_0$ and $B_1$ while preserving $C \cap T = \{v\}$.
   - *Uniqueness of shortest length-$(\rho - 1)$ paths in $C$:* For any distinct $a, b \in C$, Lemma B1 produces $Y \in \operatorname{supp}(\tilde{g}_K)$ with $a \in T(Y)$ and $b \in B_0(Y)$; every length-$(\rho - 1)$ path between $a$ and $b$ in $K$ extends via $b x_0$ to a shortest $\rho$-bridge between $a$ and $x_0$ in $Y$, hence is unique by Unique Shortest Bridges (`MINSTAR_MATCHING_AND_ASYMPTOTIC_REGIME1_ERC.md` Theorem 1.2). Denote this unique path by $R_{ab}$; by `(SEP-)`, all internal vertices of $R_{ab}$ lie in $V(K) \setminus W$.
   - *Pairwise internal vertex-disjointness:* Take any two distinct unordered pairs $\{a_1, b_1\} \ne \{a_2, b_2\}$ in $C$. By Lemma B1, pick $Y_1 \in \operatorname{supp}(\tilde{g}_K)$ fixing the occupied block set of $C$ (which includes $B_0, B_1$) such that $a_1 \in T(Y_1)$, $b_1 \in B_0(Y_1)$, and:
     - **Case I (pairs share a vertex, say $a_2 = a_1$, $b_2 \notin \{a_1, b_1\}$):** place $b_2 \in B_1(Y_1)$.
     - **Case II (pairs are disjoint, $s \ge 4$):** place $a_2 \in B_1(Y_1)$ (and $b_2$ in some other block $B_j$, $j \notin \{0, 1\}$).
     In $Y_1$, $Q_1 := R_{a_1 b_1} + b_1 x_0$ is a shortest $\rho$-bridge between $a_1$ and $x_0$. Put $K' := Y_1 - V(Q_1)$ and $W' := V_\delta(K')$. Since $V(Q_1) \cap W = \{a_1, b_1\}$ is disjoint from $B_1(Y_1)$ and $x_2 \notin V(Q_1)$, we have $N_{Y_1}(x_1) \cap V(Q_1) = \{x_0\}$, so $d_{K'}(x_1) = \delta$, i.e. **$x_1 \in W'$**.
     Write $R_{a_2 b_2} = (p_0, p_1, \dots, p_{\rho - 1})$ with $p_{\rho - 1} = b_2$ in Case I ($p_0 = a_1$) and $p_0 = a_2$ in Case II ($p_{\rho - 1} = b_2$). Suppose for contradiction $R_{a_2 b_2}$ meets $V(Q_1) \setminus \{a_1\}$ in Case I (or $V(Q_1)$ in Case II):
     - In Case I ($p_0 = a_1 \in V(Q_1)$, $p_{\rho - 1} = b_2 \notin V(Q_1)$): let $a \in \{1, \dots, \rho - 2\}$ be the **largest** index with $p_a \in V(Q_1)$ ($a \ge 1$ by assumption) and put $w^* := p_{a + 1} \in V(K) \setminus V(Q_1) \subset V(K')$. Since $w^*$ is either an internal vertex of $R_{a_2 b_2}$ (in $V(K) \setminus W \subset L(Y_1)$) or $b_2 \in B_1(Y_1) \subset L(Y_1)$, and has unique neighbor $p_a$ on $Q_1$, we get $w^* \in W' \setminus \{x_1\}$, while $(w^* = p_{a+1}, \dots, p_{\rho - 1} = b_2, x_1)$ is a simple path in $K'$ of length $(\rho - 1 - (a + 1)) + 1 = \rho - 1 - a \le \rho - 2 < \rho - 1$, contradicting `(SEP-)` in $K'$!
     - In Case II ($p_0 = a_2 \notin V(Q_1)$, $p_{\rho - 1} = b_2 \notin V(Q_1)$): let $a \in \{1, \dots, \rho - 2\}$ be the **smallest** index with $p_a \in V(Q_1)$ and put $w^* := p_{a - 1} \in V(K) \setminus V(Q_1) \subset V(K')$. Again $w^* \in L(Y_1)$ (either $a_2 \in B_1(Y_1)$ if $a = 1$, or an internal vertex of $R_{a_2 b_2}$ in $V(K) \setminus W$ if $a \ge 2$) has unique neighbor $p_a$ on $Q_1$, so $w^* \in W' \setminus \{x_1\}$, while $(w^* = p_{a-1}, \dots, p_0 = a_2, x_1)$ is a simple path in $K'$ of length $(a - 1) + 1 = a \le \rho - 2 < \rho - 1$, contradicting `(SEP-)` in $K'$!
   - *Degree bound $s \le \delta + 1$:* Since the $s - 1$ shortest paths $\{R_{vu} : u \in C \setminus \{v\}\}$ are pairwise internally vertex-disjoint, they use pairwise distinct first edges incident to $v$ in $K$, forcing $s - 1 \le d_K(v) = \delta$, i.e. **$s \le \delta + 1$**. In particular, a full clique $K_{\rho + 2}$ occupies all $n = \rho + 1 \ge 4$ blocks (hence adjacent blocks), forcing $\rho + 2 \le \delta + 1 \iff \rho \le \delta - 1$. $\square$

---

### Step 4. Proof of Theorem 4 (General Co-Occurring Bridge Wall)

Assume `(ERC)` and (7) ($C_-(K_P) = \varnothing$ on every $(X, P) \in \mathscr{M}$). Fix $(X, P) \in \mathscr{M}$ ($K := K_P$, $W := W_P$).

1. **Proof of Part 1 (Strong directional exclusion):**
   Let $ab \in E(\mathcal{B}_\rho^*(K))$. By definition, $\operatorname{dist}_K(a, b) = \rho$ and there exists $Y \in \operatorname{supp}(\tilde{g}_K)$ with $a, b \in T'(Y)$. By Unique Shortest Bridges (`MINSTAR_MATCHING_AND_ASYMPTOTIC_REGIME1_ERC.md` Theorem 1.2), there is a unique length-$\rho$ path $Q = (a = y_0, y_1, \dots, y_{\rho - 1}, y_\rho = b)$ in $K$, which is a shortest $\rho$-bridge of $Y$ with all internal vertices $y_1, \dots, y_{\rho - 1} \in V(K) \setminus W$.
   Suppose for contradiction there exists $w \in W \setminus \{a, b\}$ and a length-$\rho$ path $R = (a = r_0, r_1 = y_1, r_2, \dots, r_\rho = w)$ in $K$ starting with the same first edge $a y_1$.
   - *Case 1 ($w \in T'(Y)$):* Then $b, w \in M(Y) \setminus \{a\}$ are distinct, and $Q - a$ and $R - a$ are length-$(\rho - 1)$ paths in $L_a = Y - a$ from $y_1 \in N_Y(a)$ to $b$ and $w$, giving $y_1 b, y_1 w \in E(D_{L_a})$, contradicting that $D_{L_a}$ is a matching (`MINSTAR_MATCHING_AND_ASYMPTOTIC_REGIME1_ERC.md` Theorem 1.1)!
   - *Case 2 ($w \notin T'(Y)$):* Say $w \in B_r(Y)$ ($0 \le r \le \rho$). Apply `(ROT)` $r$ times to $Y$ to obtain $Y^* \in \operatorname{supp}(\tilde{g}_K)$ with $T'(Y^*) = T'(Y) \supseteq \{a, b\}$ and $w \in B_0(Y^*)$ (so $w x_0 \in E(Y^*)$). Still $Q$ is a shortest $\rho$-bridge of $Y^*$, so $(Y^*, Q) \in \mathscr{M}$; set $K_Q := Y^* - V(Q)$ and $W_Q := V_\delta(K_Q)$.
     - *Check $x_0 \in W_Q$:* $x_0 \in M(Y^*) \setminus V(Q)$ has $N_{Y^*}(x_0) = \{x_1\} \cup B_0(Y^*)$, which is disjoint from $V(Q) \subseteq V(K)$ (since $V(Q) \cap W = \{a, b\} \subseteq T'(Y^*)$ is disjoint from $B_0(Y^*)$). Hence $d_{K_Q}(x_0) = \delta$, i.e. $x_0 \in W_Q$.
     - *Last intersection of $R$ with $Q$:* We have $r_0 = a \in V(Q)$, **$r_1 = y_1 \in V(Q)$**, and $r_\rho = w \notin V(Q)$ (as $w \in B_0(Y^*)$). Let $j \in \{1, 2, \dots, \rho - 1\}$ be the **largest** index with $r_j \in V(Q)$ (note $j \ge 1$), and set $z := r_{j + 1} \in V(K) \setminus V(Q) \subset V(K_Q)$.
     - *Check $z \in W_Q \setminus \{x_0\}$:* If $j + 1 = \rho$, then $z = w \in B_0(Y^*) \subset L(Y^*)$. If $j + 1 < \rho$, then $z$ cannot lie in $W$ (otherwise by (7) in $K$, $\operatorname{dist}_K(a, z) \ge \rho$ and $\operatorname{dist}_K(z, w) \ge \rho$, forcing $|E(R)| \ge 2\rho > \rho$), so $z \in V(K) \setminus W \subset L(Y^*)$. Thus $d_{Y^*}(z) = \delta + 1$; because $z$ is adjacent to $r_j \in V(Q)$ and no vertex of $K_Q$ has $\ge 2$ neighbors in $V(Q)$, we get $d_{K_Q}(z) = \delta$, i.e. $z \in W_Q$, and $z \ne x_0$ (as $V(K) \cap V(P) = \varnothing$).
     - *Distance contradiction:* By maximality of $j$, the suffix $(z = r_{j+1}, \dots, r_\rho = w)$ lies in $K_Q$, and appending $w x_0 \in E(K_Q)$ yields a simple $z$–$x_0$ path in $K_Q$ of length
       $$
       \big(\rho - (j + 1)\big) + 1 = \rho - j \le \rho - 1 \qquad (\text{since } j \ge 1),
       $$
       contradicting (7) in $K_Q$ ($\operatorname{dist}_{K_Q}(z, x_0) \ge \rho$)!

2. **Proof of Parts 2 & 3 ($\Delta(\mathcal{B}_\rho^*(K)) \le \delta$, cap (9), and quadratic level set):**
   Fix $a \in W$. By Part 1, sending each $b \in N_{\mathcal{B}_\rho^*(K)}(a)$ to the first vertex $y_1(b) \in N_K(a)$ of the unique length-$\rho$ path $Q_{ab}$ in $K$ defines an injection $N_{\mathcal{B}_\rho^*(K)}(a) \hookrightarrow N_K(a)$, proving $d_{\mathcal{B}_\rho^*(K)}(a) \le d_K(a) = \delta$ and hence (8). Finally, since $C_-(K) = \varnothing$ forces $c_0(Y) = c_\rho(Y) = 0$ in Theorem 3 (5), every $Y = (B_0, \dots, B_\rho; T) \in \operatorname{supp}(\tilde{g}_K)$ satisfies $\mu_\rho = 1 + e(\mathcal{B}_\rho^*(K)[T]) = 1 + \sum_{ab \in E(\mathcal{B}_\rho^*(K))} z_a(Y) z_b(Y)$, and handshaking on the $(q - 2)$-vertex graph $\mathcal{B}_\rho^*(K)[T]$ of maximum degree $\le \delta$ yields $e(\mathcal{B}_\rho^*(K)[T]) \le \lfloor \frac{\delta(q - 2)}{2} \rfloor$, proving (9). $\square$

---

## 3. Exact Signed-Kernel Transfer Matrix, Structural Obstructions, and Finite Verification

### 3.1. What transfers to signed high-core kernels $F_C$ vs. what requires `(ROT)` or two-orbit `(ERC)`

| Result | Signed kernel `(SK)` (incl. high cores $F_C$) | `(SK)` + `(ROT)` | Two-orbit `(ERC)` |
|---|---|---|---|
| $E(K_P[W_P]) = \varnothing$ and $2 \le D_* < \infty$ (Thm 1.1) | **Yes** | Yes | Yes |
| Global contraction: no internal switch $s \in T_P \setminus \{v\}$ (Thm 1.2–1.3) | **Yes** | Yes | Yes |
| 3-term card equation $f(X) + f(Z+vx_0) + f(Z+vx_\rho) = 0$ (Thm 1.3) | **Yes** | Yes | Yes |
| Exact unique opposite-sign endpoint completion (Thm 1.4) | No (needs ternary magnitudes) | No | **Yes** |
| Vacancy locking Lemma B1 on $C_{\le \rho - 1}(K)$ or $\Lambda_K$ at $\mu_\rho \equiv 1$ (Thm 2.1) | **Yes** | Yes | Yes |
| Exclusion of endpoint-to-endpoint teleportation $R_y \ne \varnothing$ at $\mu_\rho \equiv 1$ (Thm 2.2) | No (needs `(ROT)`) | **Yes** | Yes |
| Disjoint $(\rho, \rho+1)$-path exchange with unique opposite completion (Cor 2.3) | No | Existence only (at $\mu_\rho \equiv 1$) | **Yes** |
| $\mu_\rho(G) = \mu_\rho(H)$ via Kelly's Lemma (Thm 3.1) | No (needs $\le 2$ orbits; automatic for 1-orbit $F_C$) | No | **Yes** |
| Universal separation `(SEP-)` & decomposition `(5)` (Thm 3.1–3.2) | No (needs `(ROT)`) | **Yes** (with $\mu_\rho(Y)$) | Yes |
| Period-2 law `(6)` & $C_-(K)$ vacancy-clique theorem (Thm 3.2–3.4) | No (needs `(ROT)` + const $\mu_\rho$) | **Yes** (if $\mu_\rho$ const) | Yes |
| Co-occurring wall $\Delta(\mathcal{B}_\rho^*(K)) \le \delta$ under $C_- \equiv \varnothing$ (Thm 4) | No (needs `(ROT)`) | **Yes** | Yes |

### 3.2. Remaining structural boundaries (why abstract constraints alone do not yet close Regime 1)

1. **Unique-bridge case ($\mu_\rho = 1$):** Theorem 2 and Corollary 2.3 narrow the entire remaining unique-bridge escape to **disjoint $(\rho, \rho+1)$-path exchanges** $X = Z + vy \leftrightarrow X' = Z + v x_0$. As earlier §V demonstrates (and `exp38` Test 2d verifies), rotation, opposite signs, unique opposite endpoint completion, and the two-path cancellation identity (eq. 11) admit a consistent $n = 4$ structural model, so closing $\mu_\rho = 1$ requires coupling the two-path operator calculus to unrestricted `(RB)` and exterior card equations.
2. **Multiple-bridge case ($\mu_\rho \ge 2$):**
   - **Removing $C_-(K)$:** While Theorem 3.3 proves every component of $C_-(K)$ is a locked clique $K_s$ ($s \le \rho + 2$) and Theorem 3.4 imposes subdivided-$K_s$ rigidity ($s \le \delta + 1$) whenever $C$ occupies cyclically adjacent blocks (eliminating full $K_{\rho + 2}$ whenever $\rho \ge \delta$), abstract period-2 link counts and bridge-change distance bounds still admit **non-adjacent** cliques — smallest survivors being single alternating $K_{n/2 + 1}$ (e.g., $K_3$ on $(0, 2)$ at $n = 4$, which can be realized by a single $K_{1,3}$ claw without violating `(SEP-)` on $K'$) and complementary multi-component pairs such as $K_2@(0) + K_2@(2)$ at $n = 4$, $K_2@(0) + K_3@(2, 4)$ at $n = 6$, and $K_2@(0) + K_4@(2, 4, 6)$ at $n = 8$.
   - **After $C_- \equiv \varnothing$:** As earlier §VI.4 demonstrates (and `exp38` Test 3f verifies), the pair-transversal complete-bipartite blowup of $C_s$ ($s \ge 4$) satisfies bounded degree $\Delta = 4$, coordinate pair annihilation, and constant quadratic statistic $e(\mathcal{B}^*[T]) = s$ on all $2^s$ transversals, so closing $\mu_\rho \ge 2$ after $C_- \equiv \varnothing$ must combine Theorem 4 with metric geometry, multi-role `(RB)`, or marked-bridge switching.

### 3.3. Independent finite verification (`exp38_check_pillars_ABCD.py`)

Although every proof in §2 is completely computer-free, we independently verified all finite falsification targets from Design Note (Round 5) §XIII Priorities 1 & 3 in `exp38_check_pillars_ABCD.py` (all checks passed with zero counterexamples):
- **Test 1 (Lemma B1 exact rational check):** Exact Gauss–Jordan nullspaces over $\mathbb{Q}$ for 10 `(RB)+(NTR)` test systems across both $k = 1$ and $k = 2$ (including $P_3, K_{1,3}, P_4, C_4, K_3, K_2+K_2, P_3+K_2$; and verifying nullity $0$ for $n = 2, k = 2, t = 2, H = P_4$ where $|P_4| = 4 > n + 1 = 3$); all basis vectors and generic combinations obey Lemma B1 identically.
- **Test 2 (Priority 1, $\rho \in \{3, 5, 7\}$, $\delta \in \{2, 3, 4\}$):** Exhaustive enumeration of all $(k + 1)^n$ cyclic occupancy tuples (up to $65{,}536$ at $\rho = 7, \delta = 4$) leaves exactly the $2$ alternating binary words; locked-component saturation leaves uniquely $S = \operatorname{odd}(n)$ ($|C_v| = 1 + n/2$); $0 / (\rho - 1)$ post-switch intersection indices $a$ survive; Case-I valid $A_y$-patterns match the Lucas counts $7, 18, 47$; earlier §V's $n = 4$ negative control is confirmed.
- **Test 3 (Priority 3, $n \in \{4, 6, 8\}$):** Kelly's Lemma inequality $m_{\min} \ge (9\rho - 3)/2 > \rho + 2$ verified for odd $\rho \le 101, \delta \le 10$; $0$ nonzero $(\pm 1)$-swap vectors on $\mathbb{Z}/n\mathbb{Z}$ are period-2; exhaustive check over all $1 + 4 + 38 + 728 = 771$ labeled connected graphs on $s \in \{2, 3, 4, 5\}$ vertices confirms **only** $K_s$ survives period-2 swap rigidity; smallest surviving abstract $C_-(K)$ configurations catalogued for $n = 4, 6, 8$; Theorem 4's directional exclusion verified across all $j \in \{1, \dots, \rho - 1\}$; earlier §VI.4's blowup of $C_4, C_5$ confirmed.
