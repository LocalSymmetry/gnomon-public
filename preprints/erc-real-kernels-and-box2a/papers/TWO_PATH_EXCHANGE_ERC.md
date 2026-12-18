# Short-Path Interior Surgery, Two-Path Operator Calculus, and Unconditional Closures in Regime 1 of the Edge Reconstruction Conjecture

Research note · 18 December 2026 · Five completely elementary, 100% computer-free theorems for Regime 1 (connected $\{\delta, \delta+1\}$-bidegreed finite simple graphs, all $\delta \ge 2$, all odd $\rho \ge 3$, all $q \ge \delta + 1$) arising from the discovery of **Short-Path Interior Surgery `(SPS)`**, **Long-Path Interior Surgery `(LPS)`**, and the exact **Two-Path Operator Calculus** at $\mu_\rho = 1$:

1. **Theorem 1 (Universal Short-Path Interior Surgery `(SPS)` — Unconditional Closure of All Odd $\rho \ge 5$ Without $\operatorname{Sym}(V)$-Invariance, and Universal Full $S_4$-Alternating Symmetry at $\rho = 3$):** **Every** real-valued signed edge-deletion kernel $f$ (not requiring $\operatorname{Sym}(V)$-invariance, girth, or two-orbit support — hence applying simultaneously to two-orbit ERC pairs and to unmasked Box 1 signed high-core descents!) supported on $\{\delta, \delta+1\}$-bidegreed graphs with independent $M$ and common odd minimum bridge length $\rho \ge 5$ vanishes identically; in particular, every connected $\{\delta, \delta+1\}$-bidegreed finite simple graph $G$ with $\delta \ge 2$ and $\rho(G) \ge 5$ is **unconditionally edge-reconstructible** (all $\delta \ge 2$, all $q \ge \delta + 1$, all $\mu_\rho \ge 1$). At the **sole surviving minimum bridge length $\rho = 3$**, every fixed-path-vertex fiber obeys the $S_4$-alternating law `(5)` over $\mathbb{R}$ without $\operatorname{Sym}(V)$-invariance, and whenever $f$ is additionally $\operatorname{Sym}(V)$-invariant, every bridge fiber $g_K(B_0, B_1, B_2, B_3; T')$ is unconditionally **full $S_4$-alternating** on $(B_0, B_1, B_2, B_3)$ over $\mathbb{R}$ (all $\delta \ge 2$, all $q \ge \delta + 1$, all $\mu_3 \ge 1$).
2. **Theorem 2 (Streamlined `(S4-ALT)` Proof of Odd $\delta \ge 3$ Closure at $q = \delta + 1$, Over $\mathbb{R}$ for $\operatorname{Sym}(V)$-Invariant Signed Kernels):** Extending `RECTANGULAR_MINBRIDGE_FIBERS_ERC.md` Corollary 3.1 to arbitrary $\operatorname{Sym}(V)$-invariant real signed kernels satisfying `(RB)` (with disjoint attachment blocks in $W$), every such kernel with **odd $\delta \ge 3$** and $q = \delta + 1$ vanishes identically (and in particular every connected $\{\delta, \delta+1\}$-bidegreed graph with odd $\delta \ge 3$ and $|M(G)| = \delta + 1$ is unconditionally edge-reconstructible for all $\rho \ge 3, \mu_\rho \ge 1$). Conversely, for even $\delta \ge 2$ and $q = \delta + 1$, every bridge fiber at $\rho = 3$ is promoted to full $S_5$-alternating symmetry on $(B_0, B_1, B_2, B_3, T)$.
3. **Theorem 3 (Unconditional Closure of All Connected $\{2, 3\}$-Bidegreed Graphs with $\mu_\rho = 1$):** Every connected $\{2, 3\}$-bidegreed finite simple graph $G$ ($\delta = 2$, all $q \ge 3$, all $\rho \ge 3$) having a unique shortest $(2, 3)$-bridge ($\mu_\rho(G) = 1$) is **unconditionally edge-reconstructible**.
4. **Theorem 4 (Exact Classification of Disjoint $(3, 4)$-Path Exchanges at $\rho = 3, \mu_3 = 1$ — All $\delta \ge 2, q \ge \delta + 1$):**
   - **(4.1)** Elementary $10$-line elimination of endpoint-to-endpoint teleportation ($R_{c_1} \ne \varnothing$, proving Design Note (Round 5) Candidate Theorem B at $\rho = 3$ directly from full $S_4$-alternating without Vacancy Locking);
   - **(4.2)** Exact $315$-parameter closed-form **Master Formula** solving `SPS + LPS + all eq.(11)` on the $9$-vertex two-path fiber $V_0 = V(P) \sqcup V(C)$;
   - **(4.3)** Exact **$BKG(7, 3)$ Unique-Solution Rigidity** (for all $D_* \ge 3$, $i_0 = 0$ is forced unconditionally without reversing $P$, and the universal contraction zeros kill all Type-`11` and Type-`00` four-sets and uniquely determine the $20{,}160$-state fiber on $V_0$ up to a single global sign $\pm 1$) and **Directional Uniqueness** (no $w \in B_1 \cup B_2 \cup B_3$ lies at distance $D_* - 1$ from $c_1$ in $K - c_0 c_1$).
5. **Theorem 5 (Unconditional Closure of $\delta = 3, q \in \{4, 5\}$ at $\mu_\rho = 1$):** Every connected $\{3, 4\}$-bidegreed finite simple graph $G$ with $q = 4$ (all $\mu_\rho \ge 1$, by Theorem 2) or $q = 5$ and $\mu_\rho(G) = 1$ is **unconditionally edge-reconstructible**.

Built directly on the independently refereed (`SOUND`) papers `MINPATH_PARITY_ERC.md`, `STAR_FIBER_ERC.md`, `PARTIAL_PURE_AND_BIDEGREED_ERC.md`, `RECTANGULAR_MINBRIDGE_FIBERS_ERC.md`, `REGIME1_Q3_CLOSURE_AND_DIHEDRAL_FIBERS_ERC.md`, and `UNIQUE_BRIDGE_CONNECTEDNESS_AND_SURGERY_ERC.md`. All algebraic dimensions, signs, and identities were additionally cross-verified by exact rational/$\mathbb{F}_p$ linear algebra in `exp39_two_path_calculus.py` and `exp40_two_path_rb_probe.py` (see `TWO_PATH_CALCULUS_ANALYSIS.md`); every proof below is completely self-contained and computer-free.

---

## 1. Setup and Standing Hypotheses

Let $V$ be a finite vertex set and $m \ge 4$ an integer. Write $\mathcal{G}_m(V)$ for the set of simple $m$-edge graphs on $V$. A **real signed edge-deletion kernel** on $\mathcal{G}_m(V)$ is any function $f : \mathcal{G}_m(V) \to \mathbb{R}$ (not assumed $\operatorname{Sym}(V)$-invariant) satisfying
$$
\sum_{e \in \binom{V}{2} \setminus E(Z)} f(Z + e) = 0 \qquad \text{for every } Z \in \mathcal{G}_{m - 1}(V). \tag{ED}
$$
We explicitly specify **$\operatorname{Sym}(V)$-invariant** whenever vertex-relabeling invariance $f(\sigma(X)) = f(X)$ ($\forall \sigma \in \operatorname{Sym}(V)$) is used. For any nonisomorphic edge-deck rival pair $(G, H)$ on $V$ with $m = |E(G)| = |E(H)|$ and $\mathcal{ED}(G) = \mathcal{ED}(H)$, the function
$$
f_{G, H}(X) := \frac{\mathbf{1}_{\mathcal{L}(G)}(X)}{|\mathcal{L}(G)|} - \frac{\mathbf{1}_{\mathcal{L}(H)}(X)}{|\mathcal{L}(H)|}
$$
is a $\operatorname{Sym}(V)$-invariant real signed edge-deletion kernel satisfying `(ED)`. For any connected $\{\delta, \delta+1\}$-bidegreed finite simple graph $G$ with $\delta \ge 2$, $M(G) := V_\delta(G) \ne \varnothing$, $L(G) := V_{\delta+1}(G) \ne \varnothing$, $q := |M(G)|$, and any nonisomorphic rival $H$, the established Regime 1 foundation (`MINPATH_PARITY_ERC.md`, `PARTIAL_PURE_AND_BIDEGREED_ERC.md`, `RECTANGULAR_MINBRIDGE_FIBERS_ERC.md`, `REGIME1_Q3_CLOSURE_AND_DIHEDRAL_FIBERS_ERC.md` Theorems 1–2) gives:
- every $X \in \operatorname{supp}(f_{G, H}) = \mathcal{L}(G) \sqcup \mathcal{L}(H)$ is connected, $\{\delta, \delta+1\}$-bidegreed with $|M(X)| = q \ge \delta + 1$, has independent $M(X)$, common odd minimum $(\delta, \delta+1)$-bridge-path length $\rho := \rho(G) = \rho(H) \in \{3, 5, 7, \dots\}$, and global girth $\operatorname{girth}(X) \ge \rho + 2$;
- $|\operatorname{Aut}(H)| = |\operatorname{Aut}(G)|$, so $|\mathcal{L}(H)| = |\mathcal{L}(G)|$ and $\tilde{f}(X) := |\mathcal{L}(G)| f_{G, H}(X) \in \{-1, 0, +1\}$;
- for any shortest $\rho$-bridge $P = (x_0, \dots, x_\rho)$ of $X \in \operatorname{supp}(f_{G, H})$, putting $K := X - V(P)$, $k := \delta - 1 \ge 1$, $t := q - 2 \ge k$, and $W := V_\delta(K)$ ($|W| = (\rho + 1)k + t$), the exterior neighborhoods $B_i := N_X(x_i) \setminus V(P)$ are pairwise disjoint $k$-subsets of $W$, $E(K[W]) = \varnothing$, and the bridge-fiber function $\tilde{g}_K(B_0, \dots, B_\rho; T') := \tilde{f}(K + P + \bigcup_{i=0}^\rho x_i B_i) \in \{-1, 0, +1\}$ satisfies `(RB)`, `(ROT)`, and `(REV)`.

**Scope distinction for Box 1 signed high cores:** Unmasked signed high-core descents $f_C$ in Box 1 (`STAR_FIBER_ERC.md` Cor. 4; `GLOBAL_CONTRACTION_AND_GENERAL_WALLS_ERC.md` §1.1) satisfy `(ED)` without $\operatorname{Sym}(V)$-invariance. **Theorem 1.1** (closing all odd $\rho \ge 5$) and the fixed-path-vertex $S_4$-alternating law **(5)** use **zero** $\operatorname{Sym}(V)$-invariance and therefore apply verbatim to Box 1 signed high cores; by contrast, **Theorem 1.2** (`(S4-ALT)` on block slots $g_K$) and **Theorem 2** (odd $\delta \ge 3, q = \delta + 1$) genuinely require $\operatorname{Sym}(V)$-invariance (without it, at $\delta = 3, q = 4, \rho = 3$ there exists a $42$-dimensional space of nonzero $S_5$-symmetric `(RB)` solutions whose product with $\operatorname{sgn}(\pi)$ on fixed $V(P)$ satisfies every fixed-vertex `(ROT)`, `(SPS)`, and `(RB)` equation).

---

## 2. Main Theorems

### Theorem 1 (Short-Path Interior Surgery `(SPS)` — Unconditional Closure of All Odd $\rho \ge 5$, and Universal Full $S_4$-Alternating Symmetry at $\rho = 3$)
Let $f : \mathcal{G}_m(V) \to \mathbb{R}$ be any real signed edge-deletion kernel satisfying `(ED)` (no $\operatorname{Sym}(V)$-invariance or girth hypothesis required) such that every $X \in \operatorname{supp}(f)$ is $\{\delta, \delta+1\}$-bidegreed ($\delta \ge 2$) with common $|M(X)| = q$, independent $M(X)$, and common odd minimum $(\delta, \delta+1)$-bridge-path length $\rho \ge 3$. Then:
1. **(Unconditional vanishing for all odd $\rho \ge 5$, including Box 1 high cores):** If $\rho \ge 5$, then **$f \equiv 0$**.
   *In particular, **every connected $\{\delta, \delta+1\}$-bidegreed finite simple graph $G$ ($\delta \ge 2$, any $q \ge \delta + 1$, any $\mu_\rho \ge 1$) with $\rho(G) \ge 5$ is unconditionally edge-reconstructible**, and every unmasked Box 1 signed $\{r, r+1\}$-bidegreed high-core kernel $f_C$ with odd $\rho \ge 5$ vanishes identically.*
2. **(Universal full $S_4$-alternating bridge fibers at $\rho = 3$):** If $\rho = 3$, then for every $X_0 \in \operatorname{supp}(f)$ and shortest $3$-bridge $P = (x_0, x_1, x_2, x_3)$ of $X_0$, the fixed-vertex path-order function $F(\pi) := f((X_0 - E(P)) + P_\pi)$ satisfies $F(\sigma \cdot \pi) = \operatorname{sgn}(\sigma) F(\pi)$ for all $\sigma \in S_4$ (no $\operatorname{Sym}(V)$-invariance needed). If in addition **$f$ is $\operatorname{Sym}(V)$-invariant**, then for every $K := X_0 - V(P)$ and every $4$-tuple $(B_0, B_1, B_2, B_3)$ of $k$-subsets of $V(K)$ (in particular, every ordered partition $(B_0, B_1, B_2, B_3; T')$ of $W := V_\delta(K)$ into four $k$-subsets and a $(q - 2)$-subset), the bridge-fiber function $g_K(B_0, B_1, B_2, B_3; T') := f(K + P + \bigcup_{i=0}^3 x_i B_i)$ satisfies
   $$
   g_K\big(B_{\sigma(0)}, B_{\sigma(1)}, B_{\sigma(2)}, B_{\sigma(3)}; T'\big) = \operatorname{sgn}(\sigma) \, g_K(B_0, B_1, B_2, B_3; T') \qquad (\forall\, \sigma \in S_4). \tag{S4-ALT}
   $$

### Theorem 2 (Streamlined Closure of All Odd $\delta \ge 3$ at $q = \delta + 1$ for $\operatorname{Sym}(V)$-Invariant Signed Kernels)
Let $f : \mathcal{G}_m(V) \to \mathbb{R}$ be a **$\operatorname{Sym}(V)$-invariant** real signed edge-deletion kernel satisfying the hypotheses of Theorem 1 together with pairwise disjoint attachment blocks $B_i(X) \subset W := V_\delta(X - V(P))$ and Rectangular Bridge-Fiber Annihilation `(RB)` on every shortest-bridge fiber (all of which hold unconditionally whenever every $X \in \operatorname{supp}(f)$ has girth $\ge 5$, and in particular for every Regime 1 ERC rival pair). Suppose $q = \delta + 1$ (so $t = q - 2 = \delta - 1 = k$ and $|W| = 5k$ at $\rho = 3$).
1. **(Odd $\delta \ge 3$, even $k = \delta - 1 \ge 2$):** **$f \equiv 0$**.
   *(Extending `RECTANGULAR_MINBRIDGE_FIBERS_ERC.md` Corollary 3.1 from ERC rival pairs to arbitrary $\operatorname{Sym}(V)$-invariant real signed kernels; in particular, every connected $\{\delta, \delta+1\}$-bidegreed finite simple graph $G$ with odd $\delta \ge 3$ and $|M(G)| = \delta + 1$ is unconditionally edge-reconstructible for all $\rho \ge 3$ and all $\mu_\rho \ge 1$.)*
2. **(Even $\delta \ge 2$, odd $k = \delta - 1 \ge 1$):** At $\rho = 3$, every bridge fiber $g_K(B_0, B_1, B_2, B_3; T')$ satisfies full **$S_5$-alternating symmetry** on the five disjoint $k$-blocks $(B_0, B_1, B_2, B_3, T')$ (extending `RECTANGULAR_MINBRIDGE_FIBERS_ERC.md` Corollary 3.1's `(EA)` to arbitrary $\operatorname{Sym}(V)$-invariant real signed kernels):
   $$
   g_K\big(B_{\sigma(0)}, B_{\sigma(1)}, B_{\sigma(2)}, B_{\sigma(3)}; B_{\sigma(4)}\big) = \operatorname{sgn}(\sigma) \, g_K(B_0, B_1, B_2, B_3; B_4) \qquad (\forall\, \sigma \in S_5,\; B_4 := T'). \tag{S5-ALT}
   $$

### Theorem 3 (Unconditional Closure of All Connected $\{2, 3\}$-Bidegreed Graphs with $\mu_\rho = 1$)
Every connected $\{2, 3\}$-bidegreed finite simple graph $G$ ($\delta = 2$, any $q = |M(G)| \ge 3$, any $\rho(G) \ge 3$) with a unique shortest $(2, 3)$-bridge path ($\mu_\rho(G) = 1$) is **unconditionally edge-reconstructible**.

### Theorem 4 (Exact Classification of Disjoint $(3, 4)$-Path Exchanges at $\rho = 3, \mu_3 = 1$)
Suppose $(G, H)$ is a connected $\{\delta, \delta+1\}$-bidegreed ERC rival pair ($\delta \ge 2, q \ge \delta + 1$) with $\mu_\rho(G) = 1$. Then $\rho = 3$ (Theorem 1), $\mu_3(H) = 1$ (by Kelly's Lemma), every $X \in \operatorname{supp}(f_{G,H})$ has a connected unique-bridge complement isomorphic to a fixed graph $K$ satisfying `(SEP)` ($\operatorname{dist}_K(a, b) \ge 3$ for distinct $a, b \in W$), and writing $W_{\mathrm{att}} := \{u \in W : \exists Y \in \operatorname{supp}(\tilde{g}_K),\, u \notin T(Y)\}$, the global minimum active boundary distance $D_* := \min\{\operatorname{dist}_K(u, v) : u \in W_{\mathrm{att}},\, v \in W \setminus \{u\}\}$ satisfies $D_* \ge 3$.

Choose any minimizing realization $X = K + P + \bigcup_{i=0}^3 x_i B_i \in \operatorname{supp}(\tilde{g}_K)$ with $P = (x_0, x_1, x_2, x_3)$, $u \in B_0$, $v = c_0 \in T(X)$, $\operatorname{dist}_K(c_0, u) = D_*$, and let $R_0 = (c_0, c_1, z_2, \dots, u)$ be a shortest $c_0$–$u$ path in $K$. Then:
1. **(No endpoint-to-endpoint teleportation — Candidate Theorem B at $\rho = 3$):** $R_{c_1} := \{t \in T(X) \setminus \{c_0\} : \operatorname{dist}_{K - c_0 c_1}(c_1, t) = 3\} \ne \varnothing$. Consequently, the unique supported alternative to $X$ in $X - c_0 c_1$ is a disjoint $(3, 4)$-path exchange $X' = X - c_0 c_1 + c_0 x_{i_0}$ ($i_0 \in \{0, 3\}$; in fact $i_0 = 0$ unconditionally by Part 3 below) whose unique shortest $3$-bridge is a path $Q_0 = (c_1, c_2, c_3, c_4) \subseteq K - c_0 c_1$ with $c_4 \in T(X) \setminus \{c_0\}$ and $L_4 := (c_0, c_1, c_2, c_3, c_4)$ an induced length-$4$ path in $K$ with zero edges to $V(P)$.
2. **(Master Formula for the $9$-vertex two-path fiber):** Let $V_0 := V(P) \sqcup \{c_0, c_1, c_2, c_3, c_4\}$ ($|V_0| = 9$) and $H_{\mathrm{ext}} := X - E(P) - E(L_4)$. Then $V_0$ is independent in $H_{\mathrm{ext}}$ with $d_{H_{\mathrm{ext}}}(w) = k$ for every $w \in V_0$. For every partition $V_0 = S \sqcup V_C$ ($|S| = 4, |V_C| = 5$), unoriented $4$-path $P'$ on $S$, and unoriented $5$-path $L'$ on $V_C$, the normalized fiber $F(P'; L') := \tilde{f}(H_{\mathrm{ext}} + P' + L') \in \{-1, 0, +1\}$ factors as $F(P'; L') = \operatorname{sgn}_S(P') \, \Psi(S; L')$ and is completely parameterized by the $315$ antisymmetric coupling integers $\lambda(S_A, S_B; c) = -\lambda(S_B, S_A; c) \in \{-2, -1, 0, +1, +2\}$ (for disjoint $4$-subsets $S_A, S_B \subset V_0$, $\{c\} = V_0 \setminus (S_A \cup S_B)$) via
   $$
   2 \Psi(S; a_0, a_1, a_2, a_3, a_4) = \operatorname{sgn}_{V_C}(a_0, a_1, a_2, a_3, a_4) \sum_{r=0}^{4} (-1)^r (-1)^{\operatorname{pos}_{V_C}(a_r)} \lambda\big(S,\, V_C \setminus \{a_r\};\, a_r\big). \tag{MASTER}
   $$
3. **($BKG(7, 3)$ Unique-Solution Rigidity & Directional Uniqueness — All $D_* \ge 3$):**
   - $z_2 \ne c_2$, the entire suffix $R_1 := (c_1, z_2, \dots, u)$ lies in $H_{\mathrm{ext}} - (V_0 \setminus \{c_1\})$, and necessarily **$i_0 = 0$** (i.e. $X' = X - c_0 c_1 + c_0 x_0$ without reversing $P$).
   - Writing $U := V_0 \setminus \{x_0, c_1\}$ ($|U| = 7$) and $V_C := V_0 \setminus S$ for each $S \in \binom{V_0}{4}$, $\Psi(S; \cdot) \equiv 0$ for all $21$ sets $S \supseteq \{x_0, c_1\}$ (Type `11`) and all $35$ sets $S \subseteq U$ (Type `00`), while on the $35 + 35 = 70$ sets $\{x_0\} \cup A$ (Type `01`) and $\{c_1\} \cup B$ (Type `10`) ($A, B \in \binom{U}{3}$), $F$ is **uniquely determined up to a global sign $\pm 1$** by the unique consistent $\pm 1$ cocycle on the bipartite Kneser graph $BKG(7, 3)$: specifically, $|\operatorname{supp}(F)| = 20{,}160$ ($10{,}080$ positive and $10{,}080$ negative states), with $\Psi(\{x_0\} \cup A; L') = \pm \operatorname{sgn}_{V_C}(L')$ iff $c_1$ lies at position $1$ or $3$ of $L'$, and $\Psi(\{c_1\} \cup B; L') = \pm \operatorname{sgn}_{V_C}(L')$ iff $x_0$ lies at position $1$ or $3$ of $L'$.
   - **(Directional Uniqueness):** No vertex $w \in B_1 \cup B_2 \cup B_3$ satisfies $\operatorname{dist}_{K - c_0 c_1}(c_1, w) = D_* - 1$; equivalently, the edge $c_0 c_1$ can be the first edge of a length-$D_*$ path in $K$ from $c_0$ to **at most one** of the four attachment blocks $B_0, B_1, B_2, B_3$.

### Theorem 5 (Unconditional Closure of $\delta = 3, q \in \{4, 5\}$ at $\mu_\rho = 1$)
Every connected $\{3, 4\}$-bidegreed finite simple graph $G$ ($\delta = 3$) with either:
1. $q = |M(G)| = 4$ (any $\rho \ge 3$, any $\mu_\rho \ge 1$), or
2. $q = |M(G)| = 5$ and $\mu_\rho(G) = 1$ (any $\rho \ge 3$)

is **unconditionally edge-reconstructible**.

---

## 3. Proofs

### Step 1. Proof of Theorem 1 (Short-Path Interior Surgery `(SPS)`)

Assume $f : \mathcal{G}_m(V) \to \mathbb{R}$ satisfies the hypotheses of Theorem 1 and $f \not\equiv 0$. Pick $X_0 \in \operatorname{supp}(f)$ and a shortest $(\delta, \delta+1)$-bridge path $P = (x_0, x_1, \dots, x_\rho)$ of odd length $\rho \ge 3$ in $X_0$, and set $n := \rho + 1 \ge 4$ (even), $K := X_0 - V(P)$, and $B_i := N_{X_0}(x_i) \setminus V(P)$ ($0 \le i \le \rho$).

Notice first that $V(P)$ has **no edges in $X_0$ other than $E(P)$**: $x_0 x_\rho \notin E(X_0)$ because $M(X_0)$ is independent, and any other chord $x_i x_j$ ($j - i \ge 2$, $(i, j) \ne (0, \rho)$) short-circuits $P$ to a $(\delta, \delta+1)$-path $(x_0, \dots, x_i, x_j, \dots, x_\rho)$ of length $\rho - (j - i) + 1 \le \rho - 1 < \rho$, contradicting minimality of $\rho$. Hence $V(P)$ is an independent set in $X_0 - E(P) = K + \bigcup_{i=0}^\rho x_i B_i$.

For every permutation $\pi = (a_0, a_1, \dots, a_\rho)$ of $V(P)$, define the simple $m$-edge graph
$$
Y(\pi) := (X_0 - E(P)) + P_\pi, \qquad P_\pi := (a_0, a_1, \dots, a_\rho),
$$
and write $F(\pi) := f(Y(\pi)) \in \mathbb{R}$. Because $P_\pi$ is unoriented, $F(\overline{\pi}) = F(\pi)$ where $\overline{\pi} := (a_\rho, \dots, a_0)$. Moreover, $F(x_0, \dots, x_\rho) = f(X_0) \ne 0$.

1. **Rotation `(ROT)` for all $\pi$:**
   First suppose $F(\pi) \ne 0$, so $Y(\pi) \in \operatorname{supp}(f)$. Delete the end edge $a_0 a_1$ to form $Z := Y(\pi) - a_0 a_1$. In $Z$, $a_0$ is the unique vertex of degree $\delta - 1$, $V_\delta(Z) = \{a_1, a_\rho\} \sqcup T$ (where $T := M(X_0) \setminus \{x_0, x_\rho\}$), and $P' := (a_1, a_2, \dots, a_\rho)$ is a $(\delta, \delta+1)$-path of length $\rho - 1 < \rho$ with endpoints $a_1, a_\rho \in V_\delta(Z)$. Every completion $Z + e \in \operatorname{supp}(f)$ must restore $a_0$ via $e = a_0 s$ ($s \in V_\delta(Z)$) and must destroy $P'$, forcing $s \in \{a_1, a_\rho\}$. Since $V(P)$ is independent in $X_0 - E(P)$, both $Z + a_0 a_1 = Y(\pi)$ and $Z + a_0 a_\rho = Y(R(\pi))$ (where $R(\pi) := (a_1, \dots, a_\rho, a_0)$) are simple, so `(ED)` at $Z$ gives $F(\pi) + F(R(\pi)) = 0$.
   If $F(\pi) = 0$, then also $F(R(\pi)) = 0$ (otherwise applying the nonzero case $\rho$ times starting at $R(\pi)$ would give $F(\pi) = (-1)^\rho F(R(\pi)) \ne 0$). Thus for **every** permutation $\pi$:
   $$
   F(R(\pi)) = -F(\pi). \tag{1}
   $$

2. **Short-Path Interior Surgery `(SPS)` for every $\pi$ and every $m \in \{1, \dots, \rho - 2\}$:**
   Fix any permutation $\pi = (a_0, \dots, a_\rho)$ of $V(P)$ and any integer $1 \le m \le \rho - 2$. Write $\pi = P_L \cdot P_R$ where $P_L := (a_0, \dots, a_m)$ (length $m \in [1, \rho - 2]$) and $P_R := (a_{m+1}, \dots, a_\rho)$ (length $\rho - m - 1 \in [1, \rho - 2]$). Delete the interior edge $a_m a_{m+1}$ from $Y(\pi)$ to obtain $Z_{\pi, m} := Y(\pi) - a_m a_{m+1}$.
   In $Z_{\pi, m}$:
   - no vertex has degree $\delta - 1$, $V_\delta(Z_{\pi, m}) = T \sqcup \{a_0, a_m, a_{m+1}, a_\rho\}$ has size $q + 2$, and all other vertices have degree $\delta + 1$;
   - both $P_L$ (endpoints $a_0, a_m \in V_\delta(Z_{\pi, m})$, length $m < \rho$) and $P_R$ (endpoints $a_{m+1}, a_\rho \in V_\delta(Z_{\pi, m})$, length $\rho - m - 1 < \rho$) are forbidden short $(\delta, \delta+1)$-paths (for length $1$, forbidden by independence of $M$; for length $\ge 2$, forbidden by $\rho(Y) = \rho$).
   Every completion $Z_{\pi, m} + u v \in \operatorname{supp}(f)$ must join two distinct nonadjacent vertices $u, v \in V_\delta(Z_{\pi, m})$ so as to destroy **both** $P_L$ and $P_R$, which forces $\{u, v\}$ to intersect both $\{a_0, a_m\}$ and $\{a_{m+1}, a_\rho\}$. Because $0 < m < m + 1 < \rho$, these two endpoint pairs are disjoint, leaving exactly four candidate edges:
   $$
   a_m a_{m+1},\qquad a_0 a_\rho,\qquad a_0 a_{m+1},\qquad a_m a_\rho.
   $$
   All four are non-edges of $Z_{\pi, m}$ (as $V(P)$ is independent in $X_0 - E(P)$) and produce the four distinct labeled graphs $Y(P_L \cdot P_R)$, $Y(P_R \cdot P_L)$, $Y(\overline{P_L} \cdot P_R)$, and $Y(P_L \cdot \overline{P_R})$. Hence `(ED)` at $Z_{\pi, m}$ yields, unconditionally for every $\pi$ and every $1 \le m \le \rho - 2$:
   $$
   F(P_L \cdot P_R) + F(P_R \cdot P_L) + F(\overline{P_L} \cdot P_R) + F(P_L \cdot \overline{P_R}) = 0. \tag{SPS}
   $$

3. **Six-line deduction of full $S_n$-alternating and vanishing for all odd $\rho \ge 5$:**
   Fix any **odd** $m \in \{1, 3, \dots, \rho - 2\}$ and any $\pi = P_L \cdot P_R$. Because $m + 1$ is even, $P_R \cdot P_L = R^{m+1}(\pi)$, so `(1)` gives $F(P_R \cdot P_L) = (-1)^{m+1} F(\pi) = F(\pi)$, reducing `(SPS)` at $\pi$ to
   $$
   2 F(\pi) + F(\overline{P_L} \cdot P_R) + F(P_L \cdot \overline{P_R}) = 0. \tag{2}
   $$
   Now apply `(SPS)` at the same odd cut $m$ to $\pi' := P_L \cdot \overline{P_R}$:
   - $P'_L \cdot P'_R = \pi'$;
   - $P'_R \cdot P'_L = R^{m+1}(\pi')$, so $F(P'_R \cdot P'_L) = F(\pi')$;
   - $P'_L \cdot \overline{P'_R} = P_L \cdot P_R = \pi$;
   - $\overline{P'_L} \cdot P'_R = \overline{P_L} \cdot \overline{P_R} = \overline{P_R \cdot P_L} = \overline{R^{m+1}(\pi)}$, so unoriented reversal invariance and `(1)` give $F(\overline{P'_L} \cdot P'_R) = F(R^{m+1}(\pi)) = F(\pi)$.
   Therefore `(SPS)` at $\pi'$ reads $2 F(\pi') + 2 F(\pi) = 0$, whence
   $$
   F(P_L \cdot \overline{P_R}) = -F(\pi). \tag{3}
   $$
   Substituting `(3)` back into `(2)` immediately yields
   $$
   F(\overline{P_L} \cdot P_R) = -F(\pi). \tag{4}
   $$
   Take $m = 1$ (valid for all odd $\rho \ge 3$): `(4)` asserts that swapping the first two positions $(a_0, a_1)$ negates $F$. Together with the $n$-cycle $R$ (an odd permutation since $n = \rho + 1$ is even, which negates $F$ by `(1)`), the transposition $(0, 1)$ and $R$ generate the full symmetric group $S_n$, proving
   $$
   F(\sigma \cdot \pi) = \operatorname{sgn}(\sigma) \, F(\pi) \qquad (\forall\, \sigma \in S_n). \tag{5}
   $$
   At $\rho = 3$, this proves the fixed-vertex law `(5)`. When $f$ is additionally $\operatorname{Sym}(V)$-invariant, fix any $4$-tuple $(B_0, B_1, B_2, B_3)$ of $k$-subsets of $V(K)$: if $g_K(B_{\tau(0)}, B_{\tau(1)}, B_{\tau(2)}, B_{\tau(3)}; T') = 0$ for all $\tau \in S_4$, then `(S4-ALT)` holds trivially ($0 = 0$); otherwise pick $\tau \in S_4$ with $X'_0 := K + P + \bigcup_{i=0}^3 x_i B_{\tau(i)} \in \operatorname{supp}(f)$ (in which $P$ is automatically a shortest $3$-bridge), apply `(5)` to $(X'_0, P)$, and relabel $V(P)$ along $P_\sigma$ via $\operatorname{Sym}(V)$-invariance to obtain `(S4-ALT)`, proving Part 2.

   For **all odd $\rho \ge 5$**:
   - **Case $\rho \equiv 1 \pmod 4$ ($\rho \ge 5$):** at $m = 1$, $P_L \cdot \overline{P_R}$ reverses the $n - 2 = \rho - 1 \equiv 0 \pmod 4$ vertices of $P_R$. Since $\binom{4a}{2} = 2a(4a - 1)$ is even, this is an even permutation of $\pi$, so `(5)` gives $F(P_L \cdot \overline{P_R}) = +F(\pi)$ while `(3)` gives $-F(\pi)$, forcing $2 F(\pi) = 0$.
   - **Case $\rho \equiv 3 \pmod 4$ ($\rho \ge 7$):** $m = 3$ is odd and satisfies $1 \le 3 \le \rho - 2$. Here $\overline{P_L} \cdot P_R$ reverses the $4$ vertices of $P_L$, which is the product of two disjoint transpositions $(0, 3)(1, 2)$ (even, $\binom{4}{2} = 6$), so `(5)` gives $F(\overline{P_L} \cdot P_R) = +F(\pi)$ while `(4)` gives $-F(\pi)$, forcing $2 F(\pi) = 0$.

   In both cases $F(x_0, \dots, x_\rho) = f(X_0) = 0$, contradicting $X_0 \in \operatorname{supp}(f)$. Thus $f \equiv 0$. $\square$

---

### Step 2. Proof of Theorem 2 (Complementary $k$-Set Parity and Odd $\delta \ge 3, q = \delta + 1$)

First we prove the elementary hypergraph parity identity on a $2k$-element set.

**Lemma 2.1 (Complementary $k$-Set Parity on a $2k$-Set).** *Let $k \ge 1$, let $S$ be a $2k$-element set, and let $h : \binom{S}{k} \to \mathbb{R}$ satisfy $\sum_{x \in S \setminus A} h(A \cup \{x\}) = 0$ for every $A \in \binom{S}{k - 1}$. Then $h(S \setminus B) = (-1)^k h(B)$ for every $B \in \binom{S}{k}$.*

*Proof.* Fix $B \in \binom{S}{k}$ and set $S_r := \sum_{C \in \binom{S}{k},\, |C \cap B| = r} h(C)$ for $0 \le r \le k$. For each $0 \le r \le k - 1$, summing $\sum_{x \in S \setminus A} h(A \cup \{x\}) = 0$ over all $A \in \binom{S}{k - 1}$ with $|A \cap B| = r$ counts every $C \in \binom{S}{k}$ with $|C \cap B| = r + 1$ exactly $r + 1$ times (by deleting one of the $r + 1$ elements of $C \cap B$) and every $C$ with $|C \cap B| = r$ exactly $k - r$ times (by deleting one of the $k - r$ elements of $C \setminus B$). Hence
$$
(r + 1) S_{r + 1} + (k - r) S_r = 0 \qquad (0 \le r \le k - 1).
$$
Multiplying $S_{r + 1} = -\frac{k - r}{r + 1} S_r$ over $r = 0, \dots, k - 1$ yields $S_k = (-1)^k \frac{k!}{k!} S_0 = (-1)^k S_0$. Since $|S| = 2k$, the unique $k$-subsets with $|C \cap B| = k$ and $|C \cap B| = 0$ are $B$ and $S \setminus B$, giving $h(B) = (-1)^k h(S \setminus B)$. $\square$

*Proof of Theorem 2.* Suppose $f \not\equiv 0$ satisfies the hypotheses of Theorem 2. By Theorem 1, $\rho = 3$ and for any $X_0 \in \operatorname{supp}(f)$ and shortest $3$-bridge $P$ with complement $K := X_0 - V(P)$ ($|W| = 4k + t = 5k$ since $B_i(X_0) \subset W$ are pairwise disjoint and $t = q - 2 = \delta - 1 = k$), $g_K \not\equiv 0$ satisfies `(S4-ALT)` and `(RB)`.

Fix any partition $W = A_0 \sqcup B_0 \sqcup C_0 \sqcup B_2 \sqcup B_3$ into five $k$-subsets, and set $\Phi(A, B) := g_K(A, B, B_2, B_3; U \setminus (A \cup B))$ for disjoint $k$-subsets $A, B \subset U := A_0 \sqcup B_0 \sqcup C_0$. By `(S4-ALT)`, $\Phi(B, A) = -\Phi(A, B)$. By `(RB)`, for any fixed $A \in \binom{U}{k}$ the function $B \mapsto \Phi(A, B)$ on $\binom{U \setminus A}{k}$ satisfies the hypothesis of Lemma 2.1 on the $2k$-set $U \setminus A$, and symmetrically for the first slot. Applying Lemma 2.1 three times gives:
- fixing slot $0$ as $A_0$ on $B_0 \sqcup C_0$: $\Phi(A_0, C_0) = (-1)^k \Phi(A_0, B_0)$;
- fixing slot $1$ as $B_0$ on $A_0 \sqcup C_0$: $\Phi(C_0, B_0) = (-1)^k \Phi(A_0, B_0)$;
- fixing slot $1$ as $C_0$ on $A_0 \sqcup B_0$: $\Phi(B_0, C_0) = (-1)^k \Phi(A_0, C_0) = (-1)^{2k} \Phi(A_0, B_0) = \Phi(A_0, B_0)$.

Meanwhile antisymmetry gives $\Phi(B_0, C_0) = -\Phi(C_0, B_0) = -(-1)^k \Phi(A_0, B_0)$. Therefore
$$
\big(1 + (-1)^k\big) \Phi(A_0, B_0) = 0.
$$
1. If $\delta \ge 3$ is odd, then $k = \delta - 1 \ge 2$ is even, so $2 \Phi(A_0, B_0) = 0 \implies \Phi \equiv 0 \implies g_K \equiv 0$, contradicting $g_K \not\equiv 0$; thus $f \equiv 0$.
2. If $\delta \ge 2$ is even, then $k = \delta - 1 \ge 1$ is odd, and applying Lemma 2.1 to slot $0$ with $(B_1, B_2, B_3)$ fixed on the $2k$-set $B_0 \sqcup T'$ gives $g_K(T', B_1, B_2, B_3; B_0) = -g_K(B_0, B_1, B_2, B_3; T')$. Together with `(S4-ALT)` on $(B_0, B_1, B_2, B_3)$, the transposition $(0, 4)$ and $S_4$ generate $S_5$ acting by $\operatorname{sgn}$, giving `(S5-ALT)`. $\square$

---

### Step 3. Proof of Theorem 3 (Complete Closure of $\delta = 2, \mu_\rho = 1$)

First observe a general Kelly's Lemma fact at $\rho = 3$ (valid for **all** $\delta \ge 2$ and $q \ge \delta + 1$):

**Lemma 3.1 (Universal $\mu_3$-Preservation).** *For any connected $\{\delta, \delta+1\}$-bidegreed ERC rival pair $(G, H)$ with $\delta \ge 2$ and $\rho(G) = \rho(H) = 3$, we have $\mu_3(G) = \mu_3(H)$.*

*Proof.* Every connected $\{\delta, \delta+1\}$-bidegreed rival pair has $q \ge \delta + 1$ and independent $M$, so $|V(G)| \ge q + \delta \ge 2\delta + 1$, giving $2m \ge \delta(2\delta + 1) \ge 10$ (and at $\delta = 2$, pairwise disjoint $N_G(u)$ for $u \in M$ give $|L| \ge 2q$ and $2m = 2q + 3|L| \ge 8q \ge 24$, while at $\delta \ge 3$, $2m \ge 3 \cdot 7 = 21$), hence $m \ge 11 > 5$. Since $M(X)$ is independent and $\rho(X) = 3$, a simple length-$3$ path $(v_0, v_1, v_2, v_3)$ in $X \in \{G, H\}$ is a shortest $3$-bridge if and only if $d_X(v_0) = d_X(v_3) = \delta$ (its internal vertices automatically have degree $\delta + 1$, else a shorter bridge would exist). Thus
$$
2 \mu_3(X) = \sum_{(v_0, v_1, v_2, v_3)} \big(\delta + 1 - d_X(v_0)\big)\big(\delta + 1 - d_X(v_3)\big),
$$
which expands as a fixed linear combination of counts of subgraphs with at most $3 + 1 + 1 = 5 < m$ edges. By Kelly's Lemma, $\mu_3(G) = \mu_3(H)$. $\square$

Next we isolate the universal $A_4$-block-stabilizer lemma for **all** $\delta \ge 2$ at $\rho = 3, \mu_3 = 1$:

**Lemma 3.2 (Universal $A_4$-Block Symmetry at $\rho = 3, \mu_3 = 1$).** *Let $(G, H)$ be a connected $\{\delta, \delta+1\}$-bidegreed ERC rival pair ($\delta \ge 2$) with $\mu_\rho(G) = 1$, and fix the unique shortest $3$-bridge $P = (x_0, x_1, x_2, x_3)$ of $G$, complement $K := G - V(P)$, and attachment blocks $\mathcal{B} := \{B_0, B_1, B_2, B_3\}$. Then the setwise stabilizer $G_{\mathcal{B}} := \operatorname{Stab}_{\operatorname{Aut}(K)}(\mathcal{B})$ preserves $W = V_\delta(K)$ and $T = W \setminus \bigcup_{i=0}^3 B_i$, and its induced action on the $4$-element block set $\mathcal{B}$ equals $A_4$ (or $S_4$).*

*Proof.* By Theorem 1, $\rho = 3$ and $\tilde{g}_K$ satisfies `(S4-ALT)`. By Lemma 3.1, $\mu_3(H) = \mu_3(G) = 1$. Since $\tilde{g}_K(B_0, B_1, B_2, B_3; T) = +1$, `(S4-ALT)` yields $Y_\sigma := K + P + \bigcup_{i=0}^3 x_i B_{\sigma(i)} \in \mathcal{S}_G \subseteq \mathcal{L}(G)$ for every $\sigma \in A_4$. For each $\sigma \in A_4$, pick an isomorphism $\phi_\sigma : Y_\sigma \xrightarrow{\sim} G$. Because $\mu_3(Y_\sigma) = \mu_3(G) = 1$, $\phi_\sigma$ maps $P$ onto $P$ — either preserving orientation ($\phi_\sigma(x_i) = x_i$ for all $i$) or reversing it ($\phi_\sigma(x_i) = x_{3 - i}$ for all $i$). Hence $\tau_\sigma := \phi_\sigma|_{V(K)} \in \operatorname{Aut}(K)$ stabilizes $W = V_\delta(K)$, permutes $\mathcal{B}$ (thus stabilizes $T$), and induces on $\mathcal{B}$ (identified with $\{0, 1, 2, 3\}$) either $\sigma^{-1}$ or $\mathrm{rev} \circ \sigma^{-1}$, where $\mathrm{rev} := (0, 3)(1, 2) \in A_4$. Therefore the image $H_{\mathcal{B}} \le \operatorname{Sym}(\mathcal{B})$ of $G_{\mathcal{B}}$ has intersection $H_{\mathcal{B}} \cap A_4$ meeting all $6$ cosets of $\langle \mathrm{rev} \rangle$ in $A_4$, so $|H_{\mathcal{B}} \cap A_4| \ge 6$ and divides $|A_4| = 12$. Because $A_4$ has no subgroup of order $6$ (any subgroup of order $6$ has index $2$, hence is normal, contains a $3$-cycle, and therefore via conjugation and inverses contains all $8$ elements of order $3$, contradiction), $H_{\mathcal{B}} \cap A_4 = A_4$. $\square$

*Proof of Theorem 3 ($\delta = 2, \mu_\rho = 1$).* Suppose for contradiction that a connected $\{2, 3\}$-bidegreed graph $G$ with $\mu_\rho(G) = 1$ admits a nonisomorphic rival $H$. By Theorem 1 and Lemma 3.1, $\rho = 3$ and $\mu_3(H) = \mu_3(G) = 1$. By `UNIQUE_BRIDGE_CONNECTEDNESS_AND_SURGERY_ERC.md` Theorem 1, $K = G - V(P)$ is **connected**. Since $\delta = 2$ ($k = 1$), each block $B_i = \{v_i\}$ is a singleton in $W = V_2(K)$, so by Lemma 3.2 the setwise stabilizer of $I := \{v_0, v_1, v_2, v_3\} \subset W$ in $\operatorname{Aut}(K)$ induces $A_4$ (or $S_4$) on $I$. Pick $\tau \in \operatorname{Stab}_{\operatorname{Aut}(K)}(I)$ inducing a $3$-cycle on $I$. This $3$-cycle fixes a unique vertex $v_* \in I \subset W$, so $\tau|_{W} \in \operatorname{Stab}_{\operatorname{Aut}(K)^W}(v_*)$ has order divisible by $3$. Hence $3 \mid |\operatorname{Stab}_{\operatorname{Aut}(K)^W}(v_*)|$. However, because $K$ is connected and $\delta = 2$, `REGIME1_Q3_CLOSURE_AND_DIHEDRAL_FIBERS_ERC.md` Theorem 2.1 implies that every prime divisor $p$ of $|\operatorname{Stab}_{\operatorname{Aut}(K)^W}(v_*)|$ satisfies $p \le \delta = 2$, contradiction! $\square$

---

### Step 4. Proof of Theorem 4 (Disjoint $(3, 4)$-Path Exchange Classification at $\rho = 3, \mu_3 = 1$)

Let $(G, H)$ satisfy the hypotheses of Theorem 4. By Theorem 1, $\rho = 3$ and `(S4-ALT)` holds; by Lemma 3.1, $\mu_3(H) = 1$; by `UNIQUE_BRIDGE_CONNECTEDNESS_AND_SURGERY_ERC.md` Theorem 1, every $X \in \operatorname{supp}(f_{G, H})$ has complement $K_P \cong K$ connected and satisfying `(SEP)` ($\operatorname{dist}_K(a, b) \ge 3$ for all distinct $a, b \in W$). Choose $X = K + P + \bigcup_{i=0}^3 x_i B_i \in \operatorname{supp}(\tilde{g}_K)$ ($\tilde{g}_K(B_0, B_1, B_2, B_3; T) = +1$, WLOG $X \cong G$) achieving $D_* := \min\{\operatorname{dist}_K(u, v) : u \in W_{\mathrm{att}},\, v \in W \setminus \{u\}\} \ge 3$ at $u \in B_0, v = c_0 \in T$, with shortest $c_0$–$u$ path $R_0 = (c_0, c_1, z_2, \dots, u)$ in $K$.

In $Z_0 := X - c_0 c_1$, $c_0$ is the unique degree-$(\delta-1)$ vertex and $V_\delta(Z_0) = \{c_1, x_0, x_3\} \sqcup (T \setminus \{c_0\})$. For any $s \in T \setminus \{c_0\}$, in $Z_0 + c_0 s$ the bridge $P$ is untouched, $u \in B_0$ remains attached, $c_1 \in V_\delta(K') \setminus \{u\}$ becomes residual, and $\operatorname{dist}_{K'}(c_1, u) \le D_* - 1 < D_*$, so $Z_0 + c_0 s \notin \operatorname{supp}(f)$ (shortest-path contraction). Since $\tilde{f}(X) = +1$ and $\tilde{f} \in \{-1, 0, +1\}$, `(ED)` at $Z_0$ leaves only $X$, $Z_0 + c_0 x_0$, and $Z_0 + c_0 x_3$, so **exactly one** of $Z_0 + c_0 x_0, Z_0 + c_0 x_3$ lies in $\operatorname{supp}(f)$ (with value $-1$).

#### Step 4.1. Proof of Part 1 ($R_{c_1} \ne \varnothing$ directly from `(S4-ALT)`)
Suppose for contradiction that $R_{c_1} = \varnothing$. Let $A_{c_1} := \{w \in W \setminus \{c_0\} : \operatorname{dist}_{K - c_0 c_1}(c_1, w) = 2\}$. For every $\sigma \in S_4$, `(S4-ALT)` puts $X_\sigma := (B_{\sigma(0)}, B_{\sigma(1)}, B_{\sigma(2)}, B_{\sigma(3)}; T) \in \operatorname{supp}(\tilde{g}_K)$ with the exact same $K, c_0, c_1, A_{c_1}, R_{c_1}$. Since $R_{c_1} = \varnothing$, the unique shortest $3$-bridge $Q$ of the supported switch $X'_\sigma = X_\sigma - c_0 c_1 + c_0 x_i$ ($i \in \{0, 3\}$) must join $c_1$ to the surviving endpoint $x_{3 - i}$ through a witness $w \in B_{\sigma(3 - i)} \cap A_{c_1}$!
- Marking a block $B_r$ by $1$ if $B_r \cap A_{c_1} \ne \varnothing$ and $0$ otherwise, every pair $\{B_{\sigma(0)}, B_{\sigma(3)}\}$ must contain a $1$. Because $\sigma \in S_4$ is arbitrary, at most one of $\{B_0, B_1, B_2, B_3\}$ can be marked $0$; hence at least three blocks are marked $1$.
- Choose $\sigma \in S_4$ so that $B_{\sigma(0)}, B_{\sigma(1)}, B_{\sigma(2)}$ are all marked $1$.
  - If $B_{\sigma(3)}$ is marked $0$, then $x_3$ has no witness, so the supported switch at $X_\sigma$ must promote $x_3$ and preserve $x_0$, giving unique $3$-bridge $Q = (c_1, z, w, x_0)$ ($w \in B_{\sigma(0)} \cap A_{c_1}$). Pick a witness $w' \in B_{\sigma(1)} \cap A_{c_1}$ with a length-$2$ path $R' = (c_1, z', w')$ in $K - c_0 c_1$; note $w' \ne w$ (disjoint blocks), so $w' \notin V(Q)$. In $K_1 := X'_\sigma - V(Q)$, $x_1$ is a boundary vertex (lost edge $x_0 x_1$ to $Q$): if $z' = z \in V(Q)$, then $w' \in W(K_1)$ is adjacent to $x_1 \in W(K_1)$ (contradicting `(SEP)`); if $z' \notin V(Q)$, then $z' \in W(K_1) \setminus \{x_1\}$ has path $z' - w' - x_1$ of length $2 < 3$ in $K_1$ (contradicting `(SEP)`!).
  - If $B_{\sigma(3)}$ is also marked $1$, then whichever of $x_0, x_3$ survives in $X'_\sigma$, its immediately-inside neighbor ($B_{\sigma(1)}$ or $B_{\sigma(2)}$) is marked $1$, giving the exact same length-$\le 2$ contradiction to `(SEP)` in $K_1$!

Hence $R_{c_1} \ne \varnothing$. Without reversing $P$, let $i_0 \in \{0, 3\}$ be the unique endpoint index with $X' := X - c_0 c_1 + c_0 x_{i_0} \in \operatorname{supp}(f)$ ($\tilde{f}(X') = -1$); its unique shortest $3$-bridge is a path $Q_0 = (c_1, c_2, c_3, c_4) \subseteq K - c_0 c_1$ with $c_4 \in T \setminus \{c_0\}$ (any path leaving $K$ onto $P$ costs $\ge 1 + 2 = 3$ edges just to hit $P$, leaving no room to reach $T$ or a second vertex of $P$ other than $x_{3 - i_0}$, and if a length-$3$ path reached $x_{3 - i_0}$ then $X'$ would have two $3$-bridges). Setting $L_4 := (c_0, c_1, c_2, c_3, c_4)$:
- For $i \in \{1, 2, 3\}$, $\min(\operatorname{dist}_K(c_i, c_0), \operatorname{dist}_K(c_i, c_4)) \le 2 < 3$, so by `(SEP)` $c_1, c_2, c_3 \notin W$; and $c_0, c_4 \in T$ have no edges to $V(P)$. Thus **zero edges** join $V(L_4)$ to $V(P)$ in $X$.
- By $\operatorname{girth}(X) \ge 5$ and independence of $M(X)$, neither $P$ nor $L_4$ has any chord in $X$.
Hence $V_0 := V(P) \sqcup V(L_4)$ ($|V_0| = 9$) is independent in $H_{\mathrm{ext}} := X - E(P) - E(L_4)$, and every $w \in V_0$ has degree $k = \delta - 1$ in $H_{\mathrm{ext}}$ with all neighbors in $V \setminus V_0$.

#### Step 4.2. Proof of Part 2 (Master Formula `(MASTER)`)
Fix the total order $x_0 < x_1 < x_2 < x_3 < c_0 < c_1 < c_2 < c_3 < c_4$ on $V_0$. For every partition $V_0 = S \sqcup V_C$ ($|S| = 4, |V_C| = 5$), unoriented $4$-path $P'$ on $S$, and unoriented $5$-path $L'$ on $V_C$, the graph $Y(P'; L') := H_{\mathrm{ext}} + P' + L'$ is simple (since $V_0$ is independent in $H_{\mathrm{ext}}$), $\{\delta, \delta+1\}$-bidegreed, with $V_\delta(Y) = T_0 \sqcup \{\text{endpoints of } P', L'\}$ ($T_0 := T \setminus \{c_0, c_4\}$). Write $F(P'; L') := \tilde{f}(Y(P'; L')) \in \{-1, 0, +1\}$.
1. **Short-path $S_4$-alternating:** Whenever $F(P'; L') \ne 0$, $P'$ is a length-$3$ $(\delta, \delta+1)$-bridge of $Y(P'; L')$, hence its unique shortest $3$-bridge; applying Step 1 eq. `(5)` (which holds identically on fixed $V(P')$ even when $F = 0$, by the contrapositive of `(ROT)` and `(SPS)`) gives $F(P'; L') = \operatorname{sgn}_S(P') \, \Psi(S; L')$ for a well-defined function $\Psi(S; L') \in \{-1, 0, +1\}$ (note $\operatorname{sgn}_S(P')$ is reversal-invariant since $\binom{4}{2} = 6$ is even).
2. **Two-path cancellation `(11)`:** For any $c \in V_0$ and disjoint unoriented $4$-paths $P'$ on $S_A$, $Q'$ on $S_B$ ($S_A \sqcup S_B = V_0 \setminus \{c\}$), in the card $Z := H_{\mathrm{ext}} + P' + Q'$, $c$ is the unique degree-$(\delta-1)$ vertex and $P', Q'$ are vertex-disjoint length-$3$ bridges. Any supported completion $Z + c s$ ($s \in V_\delta(Z)$) must destroy at least one of $P', Q'$ (else $\mu_3 \ge 2$), forcing $s$ to be one of the four endpoints of $P'$ or $Q'$. Hence `(ED)` at $Z$ yields
   $$
   \operatorname{sgn}_{S_A}(P') \big(\Psi(S_A; c Q') + \Psi(S_A; Q' c)\big) + \operatorname{sgn}_{S_B}(Q') \big(\Psi(S_B; c P') + \Psi(S_B; P' c)\big) = 0. \tag{6}
   $$
   Multiplying `(6)` by $\operatorname{sgn}_{S_A}(P') \operatorname{sgn}_{S_B}(Q')$ separates the variables $P'$ and $Q'$, proving that $\lambda(S_A, S_B; c) := \operatorname{sgn}_{S_B}(Q') \big(\Psi(S_A; c Q') + \Psi(S_A; Q' c)\big)$ depends only on $(S_A, S_B, c)$ and satisfies $\lambda(S_B, S_A; c) = -\lambda(S_A, S_B; c)$.
3. **Odd-cycle inversion:** Fix $S \in \binom{V_0}{4}$, $V_C := V_0 \setminus S$, and any cyclic ordering $C = (a_0, a_1, a_2, a_3, a_4)$ of $V_C$. Writing $U_j := \Psi(S; C - a_j a_{j+1})$ ($j \in \mathbb{Z}_5$) and $Q_j := (a_{j+1}, a_{j+2}, a_{j+3}, a_{j+4})$, the definition of $\lambda$ gives
   $$
   U_j + U_{j - 1} = \Psi(S; a_j Q_j) + \Psi(S; Q_j a_j) = \operatorname{sgn}_{V_C \setminus \{a_j\}}(Q_j) \, \lambda(S, V_C \setminus \{a_j\}; a_j).
   $$
   Because cyclic shifts on $5$ elements are even permutations, $\operatorname{sgn}_{V_C}(a_j, Q_j) = \operatorname{sgn}_{V_C}(a_0, a_1, a_2, a_3, a_4)$; moving $a_j$ to its sorted index $\operatorname{pos}_{V_C}(a_j)$ in $V_C$ incurs $\operatorname{pos}_{V_C}(a_j)$ inversions, so $\operatorname{sgn}_{V_C \setminus \{a_j\}}(Q_j) = (-1)^{\operatorname{pos}_{V_C}(a_j)} \operatorname{sgn}_{V_C}(a_0, a_1, a_2, a_3, a_4)$. Inverting $U_j + U_{j-1} = K_j$ over $\mathbb{Z}_5$ ($2 U_4 = K_4 - K_3 + K_2 - K_1 + K_0$) yields `(MASTER)` identically! *(Note that `(MASTER)` automatically satisfies all Long-Path Interior Surgery equations `(LPS)`, since for every split $L' = P_L \cdot P_R$ on $V_C$, the four alternating sums cancel identically coefficient-by-coefficient in each $\lambda$.)*

#### Step 4.3. Proof of Part 3 ($BKG(7, 3)$ Unique-Solution Rigidity and Directional Uniqueness)
1. **Proof that $z_2 \ne c_2$ (Subcase 3B):**
   In $X' = X - c_0 c_1 + c_0 x_{i_0}$ ($\tilde{f}(X') = -1$), $Q_0 = (c_1, c_2, c_3, c_4)$ is the unique shortest $3$-bridge. Applying `(ROT)` once to $Q_0$ yields $X'' := X' - c_1 c_2 + c_4 c_1 \in \operatorname{supp}(f)$ with $\tilde{f}(X'') = +1$ and unique shortest $3$-bridge $Q_0^{(1)} = (c_2, c_3, c_4, c_1)$. Deleting $c_0 x_{i_0}$ from $X''$ gives $Z'' := H_{\mathrm{ext}} + P + Q_0^{(1)}$; its only four candidate completions are $Z'' + c_0 s$ with $s \in \{x_{i_0}, x_{3 - i_0}, c_1, c_2\}$. Since $\tilde{f}(Z_0 + c_0 x_{3 - i_0}) = 0$ (as $\tilde{f}(X) + \tilde{f}(X') = 0$ already saturated $Z_0$), `(ROT)` on $Q_0$ forces $\tilde{f}(Z'' + c_0 x_{3 - i_0}) = 0$. Hence `(ED)` at $Z''$ gives
   $$
   \tilde{f}(Z'' + c_0 c_2) + \tilde{f}(Z'' + c_0 c_1) = -\tilde{f}(X'') = -1,
   $$
   so at least one of $Y_1 := Z'' + c_0 c_2$ (long path $(c_0, c_2, c_3, c_4, c_1)$, residual endpoints $c_0, c_1$) and $Y_2 := Z'' + c_0 c_1$ (long path $(c_0, c_1, c_4, c_3, c_2)$, residual endpoints $c_0, c_2$) lies in $\operatorname{supp}(f)$.
   Suppose for contradiction $z_2 = c_2$, so $R_0 = (c_0, c_1, c_2, z_3, \dots, u)$. Then the suffix $R_2 := (c_2, z_3, \dots, u)$ has length $D_* - 2$ and avoids $\{c_0 c_1, c_1 c_2\}$, hence survives in both $K(Y_1) := Y_1 - V(P)$ and $K(Y_2) := Y_2 - V(P)$ (note $u \in B_0(P)$ remains attached to $P$ and $u \notin V(L_4)$):
   - in $K(Y_1)$, $c_0 \in T(Y_1)$ and $c_0 c_2 \in E(K(Y_1))$, giving $\operatorname{dist}_{K(Y_1)}(c_0, u) \le 1 + (D_* - 2) = D_* - 1 < D_*$, impossible;
   - in $K(Y_2)$, $c_2 \in T(Y_2)$, giving $\operatorname{dist}_{K(Y_2)}(c_2, u) \le D_* - 2 < D_*$, impossible.
   Contradiction! Thus $z_2 \ne c_2$.

2. **Proof that $R_1 := (c_1, z_2, \dots, u)$ avoids $V_0 \setminus \{c_1\}$, and proof that $i_0 = 0$:**
   Because $L_4$ has no chords and $z_2 \notin \{c_0, c_2\}$, $z_2 \notin V(L_4)$; also $V(R_1) \subseteq V(K)$ avoids $V(P)$, so $z_2 \in B(Q_0)$ is an attached boundary vertex of $K' := X' - V(Q_0)$ (attached to $c_1$). If $R_1$ later met $V(Q_0) \setminus \{c_1\} = \{c_2, c_3, c_4\}$ (impossible at $D_* = 3$ since $R_1 = (c_1, z_2, u)$ and $u \notin V(L_4)$), let $z_a \in \{c_2, c_3, c_4\}$ ($3 \le a \le D_* - 1$) be the first such vertex. Then $z_{a - 1} \in B(Q_0)$ is adjacent to $z_a \in V(Q_0) \setminus \{c_1\}$: if $a = 3$, $z_2 = z_{a - 1}$ is adjacent to both $c_1$ and $z_3$, contradicting pairwise disjointness of $Q_0$'s attachment blocks in $X'$; if $a \ge 4$, $z_2 \in B(Q_0)$ and $z_{a - 1} \in W(K') \setminus \{z_2\}$ satisfy $\operatorname{dist}_{K'}(z_2, z_{a - 1}) \le a - 3 \le D_* - 4 < D_*$, contradicting minimality of $D_*$. Thus $R_1 \subseteq H_{\mathrm{ext}} - (V_0 \setminus \{c_1\})$.

   Now we immediately exclude $i_0 = 3$: if $X' = X - c_0 c_1 + c_0 x_3 \in \operatorname{supp}(f)$, then in $K' = X' - V(Q_0)$ we have $z_2 \in B(Q_0) \subseteq W_{\mathrm{att}}(K')$ and $x_0 \in T(X') \subseteq W(K') \setminus \{z_2\}$ (since $x_0$ was not promoted by $c_0 x_3$), joined by the path $(z_2, \dots, u, x_0) \subseteq K'$ of length $(D_* - 2) + 1 = D_* - 1 < D_*$, contradicting minimality of $D_*$! Therefore **$i_0 = 0$** unconditionally (so $X' = X - c_0 c_1 + c_0 x_0$ without ever reversing $P$, and $u x_0 \in E(H_{\mathrm{ext}})$ holds as chosen).

3. **$BKG(7, 3)$ rigidity and Directional Uniqueness:**
   Set $U := V_0 \setminus \{x_0, c_1\}$ ($|U| = 7$). Because $R_1 = (c_1, z_2, \dots, u)$ and $u x_0$ lie entirely in $H_{\mathrm{ext}}$ with all internal vertices $z_2, \dots, u$ in $V \setminus V_0$, for every $S \in \binom{V_0}{4}$ and $Y = H_{\mathrm{ext}} + P' + L'$ ($V(P') = S$):
   - **Type `11` ($\{x_0, c_1\} \subseteq S$):** Both $z_2$ (attached to $c_1$) and $u$ (attached to $x_0$) lie in $B(P')$, with $z_2 \ne u$ (else $\operatorname{dist}_K(c_0, u) = 2 < 3$) and $\operatorname{dist}_{K(Y)}(z_2, u) \le D_* - 2 < D_*$, contradicting minimality of $D_*$. Hence $\Psi(S; \cdot) \equiv 0$, so $\lambda(S, S'; v) = 0$ for every Type-`11` set $S$.
   - **Type `01` ($x_0 \in S, c_1 \notin S$, so $S = \{x_0\} \cup A$, $A \in \binom{U}{3}$):** Here $u \in B(P')$ is attached to $x_0$. If $c_1$ is an endpoint of $L'$, then $c_1 \in T(Y)$ satisfies $\operatorname{dist}_{K(Y)}(c_1, u) \le D_* - 1 < D_*$, impossible. Writing $m_v := (-1)^{\operatorname{pos}_{V_C}(v)} \lambda(S, V_C \setminus \{v\}; v)$ for $v \in V_C = \{c_1\} \cup (U \setminus A)$, `(MASTER)` therefore forces $\sum_{a \in E} m_a - \sum_{b \notin E} m_b = 0$ for all $6$ three-subsets $E \subset V_C$ containing $c_1$. Subtracting $E_1 = \{c_1, i, k\}$ from $E_2 = \{c_1, j, k\}$ gives $2(m_i - m_j) = 0$, so all four $m_v$ ($v \in U \setminus A$) equal a single scalar $\alpha(A)$, and then $E = \{c_1, i, j\}$ gives $m_{c_1} + 2\alpha(A) - 2\alpha(A) = 0$, i.e. **$m_{c_1} = 0$**! Substituting into `(MASTER)` gives $\Psi(\{x_0\} \cup A; L') = \operatorname{sgn}_{V_C}(L') \, \alpha(A)$ when $c_1$ is at position $1$ or $3$ of $L'$, and $0$ otherwise.
   - **Type `10` ($c_1 \in S, x_0 \notin S$, so $S = \{c_1\} \cup B$, $B \in \binom{U}{3}$):** Symmetrically, $z_2 \in B(P')$ is attached to $c_1$. If $x_0$ is an endpoint of $L'$, then $x_0 \in T(Y)$ satisfies $\operatorname{dist}_{K(Y)}(z_2, x_0) \le (D_* - 2) + 1 = D_* - 1 < D_*$, impossible. By the exact same $6$-equation deduction, all four weights $n_v$ ($v \in U \setminus B$) equal a single scalar $\beta(B)$, and **$n_{x_0} = 0$**!
   - **Type `00` ($S \subset U$):** For every $v \in V_0 \setminus S$, the partner $S' := V_0 \setminus (S \cup \{v\})$ is either Type `11` (when $v \in U \setminus S$, giving $\lambda = 0$), Type `10` with $v = x_0$ (giving $\lambda = \pm n_{x_0} = 0$), or Type `01` with $v = c_1$ (giving $\lambda = \pm m_{c_1} = 0$). Hence all five weights of $S$ vanish and $\Psi(S; \cdot) \equiv 0$ automatically!
   - **Unique determination on $BKG(7, 3)$:** For every disjoint pair $A, B \in \binom{U}{3}$ with $\{c\} = U \setminus (A \cup B)$, antisymmetry $\lambda(\{x_0\} \cup A, \{c_1\} \cup B; c) = -\lambda(\{c_1\} \cup B, \{x_0\} \cup A; c)$ ties $\alpha(A) = \pm \beta(B)$ with a fixed sign along every edge of the connected bipartite Kneser graph $BKG(7, 3)$ ($35 + 35 = 70$ vertices, $4$-regular). Under our fixed total order $x_0 < x_1 < x_2 < x_3 < c_0 < c_1 < c_2 < c_3 < c_4$, $\operatorname{sgn}_{V(P)}(P) = \operatorname{sgn}_{V(L_4)}(L_4) = +1$, so starting from $\alpha(\{x_1, x_2, x_3\}) = \Psi(V(P); L_4) = +1$, every $\alpha(A)$ and $\beta(B)$ is uniquely determined in $\{-1, +1\}$ (and is nonzero!), yielding $70 \times 12 \times 24 = 20{,}160$ nonzero states ($10{,}080$ positive and $10{,}080$ negative). *(Moreover, the cocycle is abstractly coboundary-consistent on $BKG(7, 3)$: reordering $V_0$ with $x_0 < c_1 < u_0 < \dots < u_6$, $\sum_{j=0}^6 j = 21$ is odd and $\operatorname{pos}_{V_0 \setminus S_A}(c) + \operatorname{pos}_{V_0 \setminus S_B}(c) = 2 + \operatorname{pos}_U(c)$, giving $-(-1)^{\operatorname{pos}_U(c)} = (-1)^{\Sigma(A)}(-1)^{\Sigma(B)}$ where $\Sigma(A) := \sum_{a \in A}\operatorname{pos}_U(a)$.)*
   - **Directional Uniqueness:** Suppose some $w \in B_r$ ($r \in \{1, 2, 3\}$) also had a length-$(D_* - 1)$ path $R'_1 = (c_1, z'_2, \dots, w)$ in $K - c_0 c_1$. Applying steps 1–2 above to the minimizing pair $(c_0, w)$ yields $z'_2 \ne c_2$ and $R'_1 \subseteq H_{\mathrm{ext}} - (V_0 \setminus \{c_1\})$. Hence in every Type-`10` graph on $S_B = V(Q_0) = \{c_1, c_2, c_3, c_4\}$, $z'_2 \in B(Q')$ has distance $\le (D_* - 2) + 1 = D_* - 1 < D_*$ to $x_r$, forbidding $x_r$ as an endpoint of $L'$ and forcing $n_{x_r} = 0$. Yet $n_{x_r} = \beta(\{c_2, c_3, c_4\}) = \pm 1 \ne 0$, contradiction! $\square$

---

### Step 5. Proof of Theorem 5 ($\delta = 3, q \in \{4, 5\}, \mu_\rho = 1$)

Case 1 ($q = 4 = \delta + 1$, all $\mu_\rho \ge 1$) is an immediate special case of Theorem 2.1 (since $\delta = 3$ is odd).

For Case 2 ($\delta = 3, q = 5, \mu_\rho(G) = 1$, so $|T| = q - 2 = 3$): suppose for contradiction that $G$ admits a nonisomorphic rival $H$. By Theorem 1, Lemma 3.1, and Theorem 4, $\rho = 3$, $\mu_3(H) = 1$, $K$ is connected, and a minimizing realization $X = (B_0, B_1, B_2, B_3; T) \in \operatorname{supp}(\tilde{g}_K)$ ($X \cong G$, $u \in B_0, c_0 \in T$, $\operatorname{dist}_K(c_0, u) = D_*$ with first edge $c_0 c_1$) satisfies Directional Uniqueness (Theorem 4.3): the edge $c_0 c_1$ is the first edge of a length-$D_*$ path in $K$ from $c_0$ to no vertex of $B_1 \cup B_2 \cup B_3$.

Applying Lemma 3.2 to $X \cong G$, $G_{\mathcal{B}} = \operatorname{Stab}_{\operatorname{Aut}(K)}(\mathcal{B})$ preserves $T$ and surjects onto $H_{\mathcal{B}} \in \{A_4, S_4\}$ on $\mathcal{B}$. Let $G_{\mathcal{B}}^+ \le G_{\mathcal{B}}$ be the preimage of $A_4 \le H_{\mathcal{B}}$ (so $\pi : G_{\mathcal{B}}^+ \twoheadrightarrow A_4$), and let $G_0 := \operatorname{Stab}_{G_{\mathcal{B}}^+}(c_0)$. Because $|T| = 3$, the orbit $\operatorname{Orb}_{G_{\mathcal{B}}^+}(c_0) \subseteq T$ has size $s = [G_{\mathcal{B}}^+ : G_0] \in \{1, 2, 3\}$. Set $H_0 := \pi(G_0) \le A_4$. From $G_0 \le G_0 \ker(\pi) \le G_{\mathcal{B}}^+$ we have $[A_4 : H_0] = [G_{\mathcal{B}}^+ : G_0 \ker(\pi)] \mid [G_{\mathcal{B}}^+ : G_0] = s \in \{1, 2, 3\}$; since $A_4$ has no subgroup of index $2$ and $V_4$ is the unique subgroup of $A_4$ of order $4$ (index $3$), necessarily $H_0 \in \{A_4, V_4\}$.

Both $A_4$ and $V_4 = \{\mathrm{id}, (01)(23), (02)(13), (03)(12)\}$ act **transitively** on $\mathcal{B} = \{B_0, B_1, B_2, B_3\}$. Therefore, for each $r \in \{0, 1, 2, 3\}$, there exists $\tau_r \in G_0$ fixing $c_0$ and mapping $B_0$ onto $B_r$. Applying $\tau_r \in \operatorname{Aut}(K)$ to the length-$D_*$ path $R_0 = (c_0, c_1, \dots, u)$ produces a length-$D_*$ path $(c_0, \tau_r(c_1), \dots, \tau_r(u))$ in $K$ from $c_0$ to $\tau_r(u) \in B_r$. If $\tau_r(c_1) = \tau_s(c_1)$ for distinct $r, s \in \{0, 1, 2, 3\}$, then applying $\tau_r^{-1} \in G_0$ (which fixes $c_0$ and maps $B_r \mapsto B_0$ and $B_s \mapsto B_{s'}$ with $s' \in \{1, 2, 3\}$) yields a length-$D_*$ path $(c_0, c_1, \dots, \tau_r^{-1}(\tau_s(u)))$ in $K$ from $c_0$ to $B_{s'}$ starting with $c_0 c_1$, contradicting Directional Uniqueness (Theorem 4.3)! Hence the four neighbors $\tau_0(c_1), \tau_1(c_1), \tau_2(c_1), \tau_3(c_1) \in N_K(c_0)$ are pairwise distinct, giving $\delta = |N_K(c_0)| \ge 4$, contradicting $\delta = 3$. $\square$

---

## 4. Exact Remaining Frontier for $\mu_\rho = 1$ and Regime 1

The five theorems above collapse the entire Regime 1 parameter space $(\delta, q, \rho, \mu_\rho)$ as follows:
- **Every odd $\rho \ge 5$** (all $\delta \ge 2$, all $q \ge \delta + 1$, all $\mu_\rho \ge 1$, including arbitrary non-$\operatorname{Sym}(V)$-invariant Box 1 signed high cores): **CLOSED** (Theorem 1.1).
- **Every odd $\delta \ge 3$ at $q = \delta + 1$** (all $\rho \ge 3$, all $\mu_\rho \ge 1$, for all $\operatorname{Sym}(V)$-invariant signed kernels and ERC rival pairs): **CLOSED** (Theorem 2.1).
- **All $\delta = 2$ at $\mu_\rho = 1$** (all $\rho \ge 3$, all $q \ge 3$): **CLOSED** (Theorem 3).
- **$\delta = 3, q \in \{4, 5\}$ at $\mu_\rho = 1$** (all $\rho \ge 3$): **CLOSED** (Theorem 5).
- **Minimal surviving frontier at $\mu_\rho = 1$:** solely $\rho = 3, \mu_3 = 1$ with either **(a)** $\delta = 3$ and $q \ge 6$ ($|T| \ge 4$, where $H_0 = C_3 \le A_4$ can stabilize $c_0$ and cycle $3 = \delta$ blocks while fixing the fourth), or **(b)** $\delta \ge 4$ and $q \ge \delta + 1$ (excluding odd $\delta \ge 5, q = \delta + 1$), where the $9$-vertex fixed-exterior two-path calculus admits the unique $20{,}160$-state $BKG(7, 3)$ solution (Theorem 4.3). Closing this residual frontier requires coupling the $BKG(7, 3)$ fiber with external `(RB)` / automorphism-orbit constraints on $K$ beyond fixed-$H_{\mathrm{ext}}$ path rewiring.
