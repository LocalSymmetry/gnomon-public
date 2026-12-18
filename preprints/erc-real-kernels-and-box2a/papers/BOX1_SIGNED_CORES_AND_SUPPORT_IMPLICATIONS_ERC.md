# Box 1 Signed High Cores at $\rho = 3$, Symmetry-Free Tight Signed-Core Closure, and Support-Implication Modules in the Edge Reconstruction Conjecture

Research note · 18 December 2026 · Manuscript (Paper #24), executing **Design Note (Round 6) Priority 2** with three completely elementary, 100% computer-free theorems (plus two unconditional ERC closure corollaries) settling: (i) the exact Box 1 signed high-core transfer audit and **complete unconditional edge reconstruction of every connected $\{r, r+1\}$-bidegreed Box 1 high core**, (ii) the **symmetry-free, non-ternary lift** of disjoint shortest $3$-bridges and $BKG(7, 3)$ seven-site mobility to arbitrary real constant-$\mu_3$ signed kernels `(SK3-CONST)` together with **tight signed-core closure at $q = \delta + 1$ for all $\delta \ge 2$** (killing the $42$-dimensional non-$\operatorname{Sym}(V)$-invariant matching obstruction at $(\delta, q) = (3, 4)$ and all $k = t \ge 1$), and (iii) the **exact algebraic classification of single-block and multi-block support-implication down-kernel modules** for all $k \ge 1$, $t \ge k$, and arbitrary directed graphs $\vec{E}$.

Built directly on `STAR_FIBER_ERC.md`, `GENERAL_HIGH_CORE_ERC.md`, `ZERO_FLOOR_AND_D1_MULTIGRAPH_ERC.md`, `GLOBAL_CONTRACTION_AND_GENERAL_WALLS_ERC.md`, `TWO_PATH_EXCHANGE_ERC.md`, `REGIME1_DISJOINT_BRIDGES_AND_CDIST_ERC.md` (Paper #22), and `REGIME1_COMPLETE_BIDEGREED_CLOSURE_ERC.md` (Paper #23). Every proof below is computer-free (building explicitly on the refereed papers in this directory; see the Referee Scope Note below for the exact imported geometric dependencies); exact rational and multi-prime finite verifications are documented in §4 (`exp48_tight_signed_core_closure.py` and `exp49_support_implication_modules.py`).

**Summary of the main results:**
1. **Theorem 1 (Exact Box 1 Signed-Core Transfer Audit & Complete Unconditional Closure of Single-Isomorphism-Class Kernels / Connected Bidegreed Box 1 High Cores):**
   - **Part 1.1 (Exact Transfer Audit):** For any Box 1 ERC rival pair $(G, H)$ ($L(G) = \varnothing \iff \delta(C) = r \ge d + 2 \ge 3$), the unmasked core measure $f_C(Y) := f(Y \cup A_0)$ on $V(C)$ satisfies edge-deletion annihilation `(ED)` and has support contained in the **single** isomorphism class $\mathcal{L}(C)$ ($\operatorname{supp}(f_C) \subseteq \mathcal{L}(C)$). Consequently:
     - $f_C$ is invariant under $\operatorname{Aut}_C(A_0) := \operatorname{im}(\operatorname{Aut}(A_0) \to \operatorname{Sym}(V(C)))$, and is **never** $\operatorname{Sym}(V(C))$-invariant (so bridge fibers of $f_C$ do **not** inherit block-permuting `(S4-ALT)` from $\operatorname{Sym}(V(C))$);
     - **every** graph isomorphism invariant — in particular **$\mu_3(Y) = \mu_3(C)$**, $\rho(Y) = \rho(C)$, $\operatorname{girth}(Y) = \operatorname{girth}(C)$, and $J_Y \cong J_C$ — is **strictly constant** across $\operatorname{supp}(f_C)$ (settling Design Note (Round 6) §V.3's common-$\mu_3$ audit affirmatively);
     - whenever $C$ is connected and $\{r, r+1\}$-bidegreed, $f_C$ automatically satisfies $\rho(C) = 3$, $\operatorname{girth}(C) \ge 5$ (proved self-contained in 10 lines), $|\mathcal{L}(G)| = |\mathcal{L}(H)|$ (exact ternarity $\tilde{f}_C \in \{-1, 0, +1\}$, proved in 3 lines via fixed-vertex `(ROT)`), and `(SK3-SINGLE)` $\implies$ `(SK3-CONST)`.
   - **Part 1.2 (Complete Closure of `(SK3-SINGLE)`):** Every nonzero single-isomorphism-class `(ED)` kernel supported on $\mathcal{L}(C)$ for a connected $\{\delta, \delta+1\}$-bidegreed graph $C$ ($\delta \ge 2$) vanishes identically ($f \equiv 0$) — because fixed-vertex `(SPS-4)` produces $Y_\sigma = (Y - E(P)) + P_\sigma \in \operatorname{supp}(f) \subseteq \mathcal{L}(C)$, forcing $Y_\sigma \cong C \cong Y$ for **every** $\sigma \in S_4$, giving Endpoint Balance $\Psi(Y_\sigma) = \Psi(Y)$ with **zero** $\operatorname{Sym}(V)$-invariance, whereupon Theorem 2.1 and Paper #23's Exchange-System Growth Closure force $|V(C)| \ge 4 + 5h$ for all $h \ge 1$.
   - **Corollary 1.3 (Unconditional ERC Closures):** Every isolate-free graph $G$ ($m \ge 4$) in **Box 1** — i.e. $L(G) = \varnothing$ (or $\delta(C) \ge d + 2$; equivalent for surviving rival pairs by `ZERO_FLOOR_AND_D1_MULTIGRAPH_ERC.md` Cor. 1b), with $r := \delta(C)$ — whose core $C = G - M$ is **connected and $\{r, r+1\}$-bidegreed** (all $d \ge 1, |M| \ge 1, A, r, q_C, \rho, \mu$) is **unconditionally edge-reconstructible**; identically, every isolate-free graph in **$d = 1$ Pure Bipartite Box 2A** whose core multigraph $\mathcal{B}$ is **simple, connected, and $\{r, r+1\}$-bidegreed** is **unconditionally edge-reconstructible**.
2. **Theorem 2 (Symmetry-Free, Non-Ternary Lift to `(SK3-CONST)` & Tight Signed-Core Closure at $q = \delta + 1$):**
   - **Part 2.1 (Symmetry-Free & Real-Linear Lift):** Replacing block-permuting `(S4-ALT)` by fixed-vertex `(SPS-4)` throughout Paper #22 removes **$\operatorname{Sym}(V)$-invariance completely** from Paper #22 Theorems 1–3; and replacing $Z_0$-ternarity by the exact `(ROT)` sum $f(Z'' + c_0 x_0) + f(Z'' + c_0 x_3) = +f(X) \ne 0$ in Paper #23 Step 1.2 removes **both $\operatorname{Sym}(V)$-invariance and ternarity** from Paper #23 Theorem 1 (forcing $f(Z_0 + c_0 x_3) = 0$ and $f(Z_0 + c_0 x_0) = -f(X)$ automatically over $\mathbb{R}$, full $BKG(7, 3)$ seven-site mobility, General Directional Uniqueness, and the mobile-block exterior distance wall $\operatorname{dist}_{K_P}(\ell, p) \ge D_* + 1 \ge 4$ for all $\ell \in V(L_4)$ and $p \in B_1 \cup B_2 \cup B_3$).
   - **Part 2.2 (Tight Signed-Core Closure — earlier Candidate Theorem D):** Every real signed kernel $f$ satisfying **`(SK3-CONST)`** (no $\operatorname{Sym}(V)$-invariance, no ternarity, arbitrary number of isomorphism orbits, constant $\mu_3 \ge 1$) with **$q = \delta + 1$** ($t = k = \delta - 1 \ge 1$, **all $\delta \ge 2$**, both even and odd) satisfies **$f \equiv 0$**. In particular, this kills the $42$-dimensional non-$\operatorname{Sym}(V)$-invariant `(RB)+(SPS-4)` matching obstruction at $(\delta, q) = (3, 4)$ and all higher tight local kernels $k = t \ge 1$.
3. **Theorem 3 (Exact Algebraic Classification of Single-Block and Multi-Block Support-Implication Modules & Replacement-Target Capacity Wall):**
   - **Part 3.1 (Single-Block Collapse):** On the $k$-subset down-kernel $\mathcal{H}_{N, k} = \ker(D_{[N]} : \mathcal{V}_{N, k} \to \mathcal{V}_{N, k-1})$ ($N = k + t, k \ge 1, t \ge k$), imposing **any** loopless directed graph $\vec{E}$ of support implications $(v \to v') : (v \notin B \implies v' \notin B)$ forces $\partial_{z_{v'}} P = 0$ for every vertex $v' \in R(\vec{E}) := \{w : \operatorname{deg}^-_{\vec{E}}(w) \ge 1\}$, yielding the exact identity
     $$\mathcal{M}(k + t, k; \vec{E}) \;=\; \mathcal{H}_{[N] \setminus R(\vec{E}),\, k}, \qquad \dim \mathcal{M}(k + t, k; \vec{E}) = \begin{cases} \binom{k + t - r}{k} - \binom{k + t - r}{k - 1} & r \le t - k, \\ 0 & r \ge t - k + 1, \end{cases}$$
     where $r := |R(\vec{E})|$ — completely independent of the edge topology of $\vec{E}$, with sharp vanishing threshold **$r \ge t - k + 1$** and exact stabilizer module $\operatorname{Res}(S^{(t - r, k)} \boxtimes \mathbf{1}_{R(\vec{E})})$.
   - **Part 3.2 (Multi-Block `(RB)` Collapse):** On the $m$-block `(RB)` kernel $\mathcal{K}_m(k, t)$ ($|W| = mk + t$, all $m \ge 1, k \ge 1, t \ge k$), imposing any loopless digraph $\vec{E}$ of residual implications $(v \in T \implies v' \in T)$ permanently locks $R(\vec{E}) \subseteq T$, giving $\mathcal{M}_m(k, t; \vec{E}) \cong \mathcal{K}_m(k, t - r)$ and the identical sharp vanishing threshold **$r \ge t - k + 1$** (with an explicit nonzero transversal witness of support size $((m + 1)!)^k$ for all $r \le t - k$).
   - **Corollary 3.3 (Replacement-Target Capacity Wall for General `(SK3-CONST)` Kernels):** Under `(SK3-CONST)` at arbitrary $t \ge k$, every attachment block $B_i(P)$ can generate at most $t - k = q - \delta - 1$ distinct forced replacement endpoints $v' \in T_P$, all of which are permanently locked in $T'$ on the fixed-$B_i$ $3$-block `(RB)` fiber.

> **Referee Audit Note (17 December 2026):** Independently refereed **`SOUND AFTER STATED FIXES`**. Specifically: (1) Part 1.1(b) establishes containment $\operatorname{Aut}_C(A_0) \le \operatorname{Stab}(f_C)$ (not necessarily equality with the full stabilizer); (2) the geometric growth closure in Theorem 1.2 and mobility prerequisites in Theorem 2.1 depend explicitly on the refereed sibling papers `REGIME1_DISJOINT_BRIDGES_AND_CDIST_ERC.md` and `REGIME1_COMPLETE_BIDEGREED_CLOSURE_ERC.md` in this directory (and an independent self-contained exclusion of $\rho \ge 5$ holds via alternating $a=2,4$ path reversals over $\mathbb{R}$); (3) Corollary 1.3 settles ambient Box 1 graphs with $\ge 3$ consecutive degrees whose high core $C$ is connected and $\{r, r+1\}$-bidegreed, strictly outside Myrvold–Ellingham–Hoffman (1987).

---

## 1. Exact Hypothesis Hierarchy and Notation

To enforce complete logical precision — with zero conflation between real-linear signed kernels, $\operatorname{Sym}(V)$-invariant kernels, single-class high-core kernels, and two-orbit ERC rival pairs — we distinguish five explicit tiers for a finite vertex set $V$ ($|V| \ge 4$) and integers $\delta \ge 2$, $q \ge \delta + 1$, $m \ge 4$, $\mu_3 \ge 1$:

| Tier | Definition | $\operatorname{Sym}(V)$-inv.? | Const. $\mu_3$? | Ternary? | Orbits |
|---|---|---|---|---|---|
| **`(SK3)`** | Nonzero $f : \mathcal{G}_m(V) \to \mathbb{R}$ satisfying `(ED)`: $\sum_{e \notin E(Z)} f(Z + e) = 0$ ($\forall Z \in \mathcal{G}_{m-1}(V)$); every $X \in \operatorname{supp}(f)$ connected, $\{\delta, \delta+1\}$-bidegreed, independent $M(X) = V_\delta(X)$ of size $q$, $\rho(X) = 3$, $\operatorname{girth}(X) \ge 5$ | **No** | **No** | **No** | Arbitrary |
| **`(SK3-CONST)`** | `(SK3)` + constant shortest-$3$-bridge count $\mu_3(X) = \mu_3 \ge 1$ on $\operatorname{supp}(f)$ | **No** | **Yes** | **No** | Arbitrary |
| **`(SK3-SYM)`** | `(SK3-CONST)` + $\operatorname{Sym}(V)$-invariance ($f(\sigma(X)) = f(X)$ $\forall \sigma \in \operatorname{Sym}(V)$) | **Yes** | **Yes** | **No** | $\ge 2$ |
| **`(SK3-SINGLE)`** | Nonzero `(ED)` kernel on $\mathcal{G}_m(V)$ with $\operatorname{supp}(f) \subseteq \mathcal{L}(C)$ for a **single** connected $\{\delta, \delta+1\}$-bidegreed graph $C$ ($M(C), L(C) \ne \varnothing$) | **Never** (Thm 1.1) | **Auto** | Auto in Box 1 | **1** |
| **`(ERC)`** | Two-orbit Regime 1 ERC rival pair $f_{G, H} = \frac{\mathbf{1}_{\mathcal{L}(G)}}{|\mathcal{L}(G)|} - \frac{\mathbf{1}_{\mathcal{L}(H)}}{|\mathcal{L}(H)|}$ | **Yes** | **Yes** | **Yes** | **2** |

Notice the exact implication diagram (where `(SK3-SINGLE)` and `(SK3-SYM)` are **disjoint**):
$$
\text{`(ERC)`} \;\Longrightarrow\; \text{`(SK3-SYM)`} \;\Longrightarrow\; \text{`(SK3-CONST)`} \;\Longrightarrow\; \text{`(SK3)`}, \qquad \text{Box 1 bidegreed } f_C \;\Longrightarrow\; \text{`(SK3-SINGLE)`} \;\Longrightarrow\; \text{`(SK3-CONST)`}.
$$

We keep the exact notation of Papers #22 and #23: $k := \delta - 1 \ge 1$, $t := q - 2 \ge k$; for $X \in \operatorname{supp}(f)$, $\mathcal{B}_3(X)$ is the set of unoriented shortest $3$-bridges of $X$, $J_X$ is the simple actual bridge graph on $M(X)$ with $b_X(u) := \deg_{J_X}(u)$, $U_{\mathrm{br}}(X) := \bigcup_{P \in \mathcal{B}_3(X)} V(P)$, $\partial U_{\mathrm{br}}(X) := U_{\mathrm{br}}(X) \cap M(X)$, and $I_{\mathrm{iso}}(X) := \{u \in M(X) : b_X(u) = 0\}$. For $(X, P) \in \mathscr{M} := \{(X, P) : X \in \operatorname{supp}(f),\, P \in \mathcal{B}_3(X)\}$ with $P = (x_0, x_1, x_2, x_3)$, set $K_P := X - V(P)$, $W_P := V_\delta(K_P) = A(P) \sqcup T_P$ where $B_i(P) := N_X(x_i) \setminus V(P)$ ($0 \le i \le 3$, pairwise disjoint $k$-sets), $A(P) := \bigsqcup_{i=0}^3 B_i(P)$, $T_P := M(X) \setminus \{x_0, x_3\}$ ($|T_P| = t$), $g_{K_P}(B'_0, B'_1, B'_2, B'_3; T') := f(K_P + P + \bigcup_{i=0}^3 x_i B'_i)$, $C_{\mathrm{dist}}(K_P) := (W_P, \{\{a, b\} : \operatorname{dist}_{K_P}(a, b) = 2\})$, and
$$
D_* := \min\Big\{\operatorname{dist}_{K_P}(u, v) : (X, P) \in \mathscr{M},\; u \in A(P),\; v \in W_P \setminus \{u\},\; \operatorname{dist}_{K_P}(u, v) < \infty\Big\}. \tag{1}
$$

---

## 2. Main Theorems

### Theorem 1 (Exact Box 1 Signed-Core Transfer Audit & Complete Unconditional Closure of Single-Class / Connected Bidegreed Box 1 High Cores)

1. **(Exact Box 1 Signed-Core Transfer Audit):** Let $G$ be a finite simple isolate-free graph ($m = |E(G)| \ge 4$, $d = \delta(G) \ge 1$, $M = V_d(G)$, $L = V_{d+1}(G)$, $C = G - M$) admitting a nonisomorphic edge-deck rival $H$ ($\mathcal{ED}(H) = \mathcal{ED}(G)$) in **Box 1** ($L(G) = \varnothing \iff \delta(C) =: r \ge d + 2 \ge 3$ by `ZERO_FLOOR_AND_D1_MULTIGRAPH_ERC.md` Corollary 1b). Fix a labeled copy $G = C \cup A_0$ on $V = M \sqcup V(C)$ with $A_0 := E_G(M, V(C))$, and define the unmasked core measure on $\mathcal{G}_{|E(C)|}(V(C))$:
   $$
   f_C(Y) := f_{G, H}(Y \cup A_0) = \frac{\mathbf{1}_{\mathcal{L}(G)}(Y \cup A_0)}{|\mathcal{L}(G)|} - \frac{\mathbf{1}_{\mathcal{L}(H)}(Y \cup A_0)}{|\mathcal{L}(H)|}. \tag{2}
   $$
   Then:
   - **(a) Single isomorphism class & universal constant graph invariants:** $f_C \not\equiv 0$ ($f_C(C) > 0$), $f_C$ satisfies `(ED)` on $V(C)$, and **$\operatorname{supp}(f_C) \subseteq \mathcal{L}(C)$** (every $Y \in \operatorname{supp}(f_C)$ is isomorphic to $C$). In particular, every isomorphism invariant of $Y$ — including $\rho(Y) = \rho(C)$, $\operatorname{girth}(Y) = \operatorname{girth}(C)$, **$\mu_\rho(Y) = \mu_\rho(C)$**, and $J_Y \cong J_C$ — is **strictly constant** across $\operatorname{supp}(f_C)$.
   - **(b) Inherited symmetry subgroup & failure of $\operatorname{Sym}(V(C))$-invariance:** $f_C$ is invariant under the side-preserving column-automorphism group $\operatorname{Aut}_C(A_0) := \{\pi \in \operatorname{Sym}(V(C)) : \exists\, \tau \in \operatorname{Sym}(M),\, (\tau, \pi) \in \operatorname{Aut}(A_0)\}$, and is **never $\operatorname{Sym}(V(C))$-invariant** (no nonzero `(ED)` kernel supported on a single isomorphism class $\mathcal{L}(C)$ can be $\operatorname{Sym}(V(C))$-invariant).
   - **(c) Automatic Regime-1 parameters and exact ternarity when $C$ is connected $\{r, r+1\}$-bidegreed:** If $C$ is connected and $\{r, r+1\}$-bidegreed ($M_C := V_r(C) \ne \varnothing$, $L_C := V_{r+1}(C) \ne \varnothing$), then $M_C$ is independent, $q_C := |M_C| \ge r + 1 \ge 4$, **$\rho(C) = 3$**, **$\operatorname{girth}(C) \ge 5$**, $|\mathcal{L}(G)| = |\mathcal{L}(H)|$ (hence $\tilde{f}_C := |\mathcal{L}(G)| f_C \in \{-1, 0, +1\}$ is ternary), and $f_C$ satisfies **`(SK3-SINGLE)`** (hence **`(SK3-CONST)`**).

2. **(Unconditional Vanishing of Every `(SK3-SINGLE)` Kernel):** Let $C$ be any connected $\{\delta, \delta+1\}$-bidegreed finite simple graph ($\delta \ge 2$, $M(C) \ne \varnothing, L(C) \ne \varnothing$), and let $f : \mathcal{G}_{|E(C)|}(V(C)) \to \mathbb{R}$ be any real edge-deletion kernel `(ED)` with $\operatorname{supp}(f) \subseteq \mathcal{L}(C)$. Then **$f \equiv 0$**.

3. **(Corollary — Complete Unconditional Closure of Connected Bidegreed High Cores in Box 1 and Simple $d = 1$ Box 2A):**
   - **(i) Box 1:** Every finite simple isolate-free graph $G$ ($m \ge 4$) with $L(G) = \varnothing$ (or $\delta(C) \ge d + 2$; equivalent for surviving rival pairs by `ZERO_FLOOR_AND_D1_MULTIGRAPH_ERC.md` Cor. 1b), setting $r := \delta(C)$, whose high core $C = G - M$ is **connected and $\{r, r+1\}$-bidegreed** (including $r$-regular $C$) is **unconditionally edge-reconstructible** (for arbitrary $d \ge 1$, $|M| \ge 1$, attachment graph $A$, $r$, $q_C$, $\rho(C)$, $\mu(C)$).
   - **(ii) Simple $d = 1$ Pure Bipartite Box 2A:** Every finite simple isolate-free graph $G$ ($m \ge 4$) in the $d = 1$ pure bipartite Box 2A regime (`ZERO_FLOOR_AND_D1_MULTIGRAPH_ERC.md` Theorem 3) whose core multigraph $\mathcal{B}$ is **simple, connected, and $\{r, r+1\}$-bidegreed** ($r \ge 3$) is **unconditionally edge-reconstructible**.

---

### Theorem 2 (Symmetry-Free, Non-Ternary Lift to `(SK3-CONST)` and Tight Signed-Core Closure at $q = \delta + 1$)

Let $f : \mathcal{G}_m(V) \to \mathbb{R}$ satisfy **`(SK3-CONST)`** (all $\delta \ge 2$, all $q \ge \delta + 1$, arbitrary constant $\mu_3 \ge 1$, **no $\operatorname{Sym}(V)$-invariance**, **no ternarity**, arbitrary number of isomorphism classes). Then:

1. **(Symmetry-Free & Real-Linear Lift of Paper #22 Theorems 1–3 and Paper #23 Theorem 1):**
   - **(a) Disjoint shortest $3$-bridges and metric separations (Paper #22 without $\operatorname{Sym}(V)$):** Every $(X, P) \in \mathscr{M}$ satisfies $c_0(X) = c_1(X) = c_2(X) = c_3(X) = 0$, $C_{\mathrm{dist}}(K_P) = \varnothing$ (hence $D_* \ge 3$), pairwise vertex-disjointness of all $\mu_3$ shortest $3$-bridges of $X$, occupied-any separation $\operatorname{dist}_{K_P}(u, v) \ge D_* \ge 3$ (`(A2a)`–`(A2b)`), universal no-teleportation $R_y(X, P, v) = R_y^{\mathrm{iso}}(X, P, v) = \{t^*\} \ne \varnothing$ at every minimizing witness, universal bridge-to-bridge separation $\operatorname{dist}_X(V(P), V(Q)) \ge D_* + 2$ (`(A3)`), automatic isolation of every minimizing witness, induced disjoint $4$-path $L_4$, and sharp bridge cap $\mu_3 \le \lfloor (q - 2)/2 \rfloor$.
   - **(b) Real-linear seven-site $BKG(7, 3)$ mobility & Directional Uniqueness (Paper #23 Theorem 1 without ternarity or $\operatorname{Sym}(V)$):** For every minimizing isolated contact $(X, P, a, c_0, \Gamma)$ ($P = (x_0, x_1, x_2, x_3)$ with $a = x_0$, $u \in B_0(P)$, $R_0 = (c_0, c_1, z_2, \dots, u) \subseteq K_P$ of length $D_*$, unique replacement $4$-path $L_4 = (c_0, c_1, c_2, c_3, c_4)$), setting $Z_0 := X - c_0 c_1$ we automatically have
     $$
     f(Z_0 + c_0 x_3) = 0, \qquad f(Z_0 + c_0 x_0) = -f(X) \ne 0 \tag{3}
     $$
     over $\mathbb{R}$ **without ternarity**; all $315$ exterior completions vanish in `(MASTER)`, the nine-vertex fiber $F(P'; L') = f(H_{\mathrm{ext}} + P' + L')$ is uniquely determined up to the single scalar $f(X) \ne 0$ on all $20{,}160$ Type-`01`/Type-`10` states of $BKG(7, 3)$ (taking values $\pm f(X)$), and General Directional Uniqueness holds.
   - **(c) Mobile-Block Exterior Distance Wall `(V.2)`:** In the setting of (b) (writing $v := c_0, b := c_1, v' := c_4$), for **every** $\ell \in V(L_4) = \{v, b, c_2, c_3, v'\}$, **every** mobile block $B_i(P)$ ($i \in \{1, 2, 3\}$), and **every** $p \in B_i(P)$,
     $$
     \operatorname{dist}_{K_P}(\ell, p) \ge D_* + 1 \ge 4; \qquad\text{in particular,}\qquad \operatorname{dist}_{K_P - vb}(b, p) \ge \operatorname{dist}_{K_P}(b, p) \ge 4. \tag{V.2}
     $$

2. **(Tight Signed-Core Closure — earlier Candidate Theorem D, ALL $\delta \ge 2$):**
   No real signed kernel $f$ satisfying **`(SK3-CONST)`** exists with
   $$
   q = \delta + 1 \qquad (\text{equivalently } t = k = \delta - 1 \ge 1,\;\text{all }\delta \ge 2\text{, both even and odd}). \tag{4}
   $$
   In particular, no nonzero vector in the $42$-dimensional non-$\operatorname{Sym}(V)$-invariant `(RB)+(SPS-4)` matching space at $(\delta, q) = (3, 4)$ ($k = t = 2$), nor in any higher tight local kernel $k = t \ge 1$, extends to a global `(SK3-CONST)` kernel.

---

### Theorem 3 (Exact Algebraic Classification of Single-Block and Multi-Block Support-Implication Modules and Replacement-Target Capacity Wall)

1. **(Single-Block Support-Implication Collapse — ALL $k \ge 1, t \ge k$, ALL Digraphs $\vec{E}$):**
   Let $k \ge 1$, $t \ge k$, $N := k + t$, and let $\mathcal{H}_{N, k} := \ker(D_{[N]} : \mathcal{V}_{N, k} \to \mathcal{V}_{N, k - 1})$ be the $k$-subset down-kernel on $[N]$ (identifying a function $h : \binom{[N]}{k} \to \mathbb{R}$ with the squarefree homogeneous degree-$k$ polynomial $P(\mathbf{z}) = \sum_{|B| = k} h(B) \prod_{w \in B} z_w$). Let $D_{\mathrm{imp}} = ([N], \vec{E})$ be **any** loopless directed graph on $[N]$, and define the support-implication module
   $$
   \mathcal{M}(N, k; \vec{E}) := \Big\{P \in \mathcal{H}_{N, k} : \forall\, (v \to v') \in \vec{E},\; \forall\, B \in \binom{[N]}{k},\; \big(v \notin B \text{ and } v' \in B\big) \implies [z^B] P = 0\Big\}. \tag{5}
   $$
   Let $R(\vec{E}) := \{v' \in [N] : \exists\, v \in [N],\, (v \to v') \in \vec{E}\}$ be the set of target vertices (in-degree $\ge 1$), set $r := |R(\vec{E})|$, and put $U := [N] \setminus R(\vec{E})$ ($|U| = N - r$). Then:
   - **(a) Exact Target Elimination:** $\partial_{z_{v'}} P = 0$ for every $P \in \mathcal{M}(N, k; \vec{E})$ and every $v' \in R(\vec{E})$; consequently,
     $$
     \mathcal{M}(N, k; \vec{E}) \;=\; \mathcal{H}_{U, k} \;=\; \ker\!\Big(D_U : \mathcal{V}_{U, k} \to \mathcal{V}_{U, k - 1}\Big). \tag{6}
     $$
   - **(b) Exact Closed-Form Dimension & Stabilizer Module:** As a representation of $\operatorname{Stab}_{S_N}(\vec{E}) \le \operatorname{Sym}(U) \times \operatorname{Sym}(R(\vec{E}))$, $\mathcal{M}(N, k; \vec{E}) \cong \operatorname{Res}\!\big(S^{(t - r, k)} \boxtimes \mathbf{1}_{R(\vec{E})}\big)$ for $r \le t - k$, and
     $$
     \dim \mathcal{M}(k + t, k; \vec{E}) = \begin{cases}
     \dbinom{k + t - r}{k} - \dbinom{k + t - r}{k - 1} = \dfrac{t - k - r + 1}{t - r + 1}\dbinom{k + t - r}{k} & \text{if } r \le t - k, \\[10pt]
     0 & \text{if } r \ge t - k + 1.
     \end{cases} \tag{7}
     $$
   - **(c) Sharp Topology-Independent Vanishing Threshold:** $\mathcal{M}(k + t, k; \vec{E}) = \{0\} \iff |R(\vec{E})| \ge t - k + 1$.

2. **(Multi-Block `(RB)` Support-Implication Collapse — ALL $m \ge 1, k \ge 1, t \ge k$):**
   For any integers $m, k \ge 1$ and $t' \ge 0$, let $\mathcal{K}_m(k, t')$ denote the real vector space of functions $g$ on ordered partitions $(B_1, \dots, B_m; T)$ of a $(mk + t')$-element set $W'$ ($|B_i| = k, |T| = t'$) satisfying Rectangular Bridge-Fiber Annihilation `(RB)` at every slot $i \in \{1, \dots, m\}$, and adopt the convention $\mathcal{K}_m(k, t') := \{0\}$ for $t' < 0$. Now fix $t \ge k$, $|W| = mk + t$, and **any** loopless directed graph $\vec{E}$ on $W$, and let $\mathcal{M}_m(k, t; \vec{E}) \subseteq \mathcal{K}_m(k, t)$ be the subspace satisfying the residual implications
   $$
   \forall\, (v \to v') \in \vec{E},\quad \forall\, (B_1, \dots, B_m; T) \in \operatorname{supp}(g):\qquad v \in T \implies v' \in T. \tag{8}
   $$
   Then every $g \in \mathcal{M}_m(k, t; \vec{E})$ satisfies **$R(\vec{E}) \subseteq T$** for every $(B_1, \dots, B_m; T) \in \operatorname{supp}(g)$. Writing $r := |R(\vec{E})|$, if $r > t$ then $R(\vec{E}) \subseteq T$ is impossible (since $|T| = t < r$) so $\mathcal{M}_m(k, t; \vec{E}) = \{0\}$; if $r \le t$, dropping $R(\vec{E})$ from $T$ induces a canonical isomorphism
   $$
   \mathcal{M}_m(k, t; \vec{E}) \;\cong\; \mathcal{K}_m\big(k,\, t - r\big) \quad \text{on } W \setminus R(\vec{E}) \qquad \big(r \le t,\;\text{and } \{0\} = \mathcal{K}_m(k, t - r)\text{ for } r > t\big), \tag{9}
   $$
   with the exact sharp vanishing threshold
   $$
   \mathcal{M}_m(k, t; \vec{E}) = \{0\} \quad \Longleftrightarrow \quad |R(\vec{E})| \ge t - k + 1. \tag{10}
   $$

3. **(Corollary — Replacement-Target Capacity Wall for General `(SK3-CONST)` Kernels):**
   Under `(SK3-CONST)` (arbitrary $t \ge k$, no $\operatorname{Sym}(V)$-invariance, no ternarity), for every $(X, P) \in \mathscr{M}$ and every $i \in \{0, 1, 2, 3\}$, let
   $$
   \mathcal{R}(X, P, i) := \Big\{v' \in T_P : \exists\, u \in B_i(P),\; v \in T_P,\; \text{shortest } v\text{–}u \text{ path } (v, b, \dots, u) \subseteq K_P \text{ of length } D_* \text{ with } R_b(X, P, v) = \{v'\}\Big\}
   $$
   be the set of forced replacement endpoints generated by minimizing contacts at block $B_i(P)$. Then every $v' \in \mathcal{R}(X, P, i)$ is permanently locked into $T'$ on the fixed-$B_i$ $3$-block `(RB)` fiber of $g_{K_P}$, and
   $$
   \big|\mathcal{R}(X, P, i)\big| \;\le\; t - k \;=\; q - \delta - 1. \tag{11}
   $$

---

## 3. Complete Computer-Free Proofs

### Step 1. Proof of Theorem 2.1 (Symmetry-Free & Real-Linear Lift to `(SK3-CONST)`)

We prove Theorem 2.1 first because Theorem 1.2 invokes it directly (zero circularity). Assume $f : \mathcal{G}_m(V) \to \mathbb{R}$ satisfies **`(SK3-CONST)`** (`(SK3)` with constant shortest-$3$-bridge count $\mu_3(X) = \mu_3 \ge 1$).

#### 1.1. Preliminary `(SK3)` foundation without $\operatorname{Sym}(V)$-invariance
By `GLOBAL_CONTRACTION_AND_GENERAL_WALLS_ERC.md` Theorem 1.1–1.3 and `TWO_PATH_EXCHANGE_ERC.md` Theorem 1.2 eq. `(5)` (none of which use $\operatorname{Sym}(V)$-invariance or ternarity):
- Every $X \in \operatorname{supp}(f)$ obeys Unique Shortest Bridges (for any $u \in M(X)$, the residual proximity graph $J_u$ of `STAR_FIBER_ERC.md` Theorem 3 is a matching with no edge inside $B_u$, and $\operatorname{girth}(X) \ge 5$ forbids two length-$3$ paths sharing the first edge);
- For every $(X, P) \in \mathscr{M}$, $P$ is induced, $B_0(P), \dots, B_3(P) \subset W_P$ are pairwise disjoint $k$-sets with $W_P = A(P) \sqcup T_P$, $E(K_P[W_P]) = \varnothing$, $g_{K_P}$ obeys `(RB)` and Vacancy Locking Lemma B1 (`GLOBAL_CONTRACTION_AND_GENERAL_WALLS_ERC.md` Theorem 2.1), $2 \le D_* < \infty$, and Global Contraction Theorem 1.3 gives $f(X) + f(Z + v x_0) + f(Z + v x_3) = 0$ at any minimizing witness $(X, P, u, v)$ with first edge $vy$ ($Z := X - vy$);
- **Fixed-vertex `(SPS-4)`:** For every $(X, P) \in \mathscr{M}$ ($P = (x_0, x_1, x_2, x_3)$) and every permutation $\sigma \in S_4$, setting $P_\sigma := (x_{\sigma(0)}, x_{\sigma(1)}, x_{\sigma(2)}, x_{\sigma(3)})$ and
  $$
  X_\sigma := \big(X - E(P)\big) + P_\sigma, \tag{12}
  $$
  we have $f(X_\sigma) = \operatorname{sgn}(\sigma) f(X) \ne 0$, hence **$X_\sigma \in \operatorname{supp}(f)$**! Notice that $V(P_\sigma) = V(P)$, so $X_\sigma$ has the **exact same** complement $K_{P_\sigma}(X_\sigma) = X_\sigma - V(P_\sigma) = K_P$, the **exact same** boundary set $W_P$, the **exact same** residual set $T_{P_\sigma}(X_\sigma) = T_P$, and the **exact same** attachment block $B_j(P)$ still attached to vertex $x_j$ — only the **roles** of $x_0, x_1, x_2, x_3$ on the path $P_\sigma$ are permuted so that $x_{\sigma(0)}$ and $x_{\sigma(3)}$ become the two endpoints of $P_\sigma$ (attached to $B_{\sigma(0)}$ and $B_{\sigma(3)}$) and $x_{\sigma(1)}, x_{\sigma(2)}$ become its internal vertices!

#### 1.2. Symmetry-free proof of Paper #22 Theorems 1, 2, and 3 under `(SK3-CONST)`
Every invocation of block-permuting `(S4-ALT)` in `REGIME1_DISJOINT_BRIDGES_AND_CDIST_ERC.md` (Paper #22) is replaced identically by the fixed-vertex `(SPS-4)` graph $X_\sigma$ of `(12)`:

1. **No shared interior vertex (Paper #22 Thm 1.1):** Already proved under `(SK3)` alone.
2. **Uniform block-link counts $c_0 = c_1 = c_2 = c_3$ and component regularity of $J_X$ (Paper #22 Thm 1.2):** Fix $(X, P) \in \mathscr{M}$ ($K := K_P$, $T := T_P$). Because $E(K[W_P]) = \varnothing$ (which at $\rho = 3$ is literally `(SEP-)`: $\operatorname{dist}_K(a, b) \ge 2$ for distinct $a, b \in W_P$), the proof of `GLOBAL_CONTRACTION_AND_GENERAL_WALLS_ERC.md` Step 3.2 decomposes the $\mu_3$ shortest $3$-bridges of $X_\sigma$ (for **every** $\sigma \in S_4$) into four disjoint classes: $P_\sigma$ ($1$); bridges between $x_{\sigma(0)}$ and $T$ ($c_{\sigma(0)}(X) := e_{C_{\mathrm{dist}}(K)}(T, B_{\sigma(0)})$); bridges between $x_{\sigma(3)}$ and $T$ ($c_{\sigma(3)}(X)$); and bridges inside $K$ with both endpoints in $T$ ($|E(J_X[T])|$, independent of $\sigma$). Since $\mu_3(X_\sigma) = \mu_3$ is constant,
   $$
   c_{\sigma(0)}(X) + c_{\sigma(3)}(X) = \mu_3 - 1 - |E(J_X[T])| \qquad (\forall\, \sigma \in S_4).
   $$
   Because $\{\sigma(0), \sigma(3)\}$ ranges over all $6$ unordered pairs in $\{0, 1, 2, 3\}$, subtracting equations for $\{i, r\}$ and $\{j, r\}$ yields $c_0(X) = c_1(X) = c_2(X) = c_3(X) =: c(X, P)$ and $b_X(x_0) = b_X(x_3) = 1 + c(X, P)$. Since this holds for every edge $x_0 x_3 \in E(J_X)$, every connected component of $J_X$ is regular!
3. **Symmetry-free Vacancy-Clique Classification of $C_{\mathrm{dist}}(K_P)$:** Let $C$ be any connected component of $C_{\mathrm{dist}}(K_P)$ ($|C| \ge 2$). Because $C_{\mathrm{dist}}(K_P)$ obeys `(NTR)` on $g_{K_P}$, Lemma B1 (`GLOBAL_CONTRACTION_AND_GENERAL_WALLS_ERC.md` Thm 2.1, no $\operatorname{Sym}(V)$) gives a supported $Y_0 \in \operatorname{supp}(g_{K_P})$ with $C \cap T(Y_0) = \{v\}$, the $|C| - 1$ vertices of $C \setminus \{v\}$ in distinct blocks, and $Y_1 := (x\; y) \cdot Y_0 \in \operatorname{supp}(g_{K_P})$ for any $x \in B_{i_1}, y \in B_{i_2}$ ($x, y \in C \setminus \{v\}$). By item 2 applied to $(Y_0, P)$ and $(Y_1, P)$, the difference $d_j := c_j(Y_1) - c_j(Y_0)$ ($0 \le j \le 3$) is **constant** in $j \in \{0, 1, 2, 3\}$ while vanishing for the two indices $j \notin \{i_1, i_2\}$! Hence $d_j \equiv 0$, forcing $\mathbf{1}_{\{vy \in E(C_{\mathrm{dist}})\}} = \mathbf{1}_{\{vx \in E(C_{\mathrm{dist}})\}}$ for all $x, y \in C \setminus \{v\}$; connectedness of $C$ and Lemma B1 swaps force $C \cong K_{|C|}$.
4. **Complete exclusion of $C_{\mathrm{dist}}(K_P)$ & pairwise-disjoint bridges (Paper #22 Thm 2):**
   - *Step 2.1 (1-or-4 dichotomy):* For $t \in T_P$, $i \in I(t)$, and any $j \in \{0, 1, 2, 3\} \setminus \{i\}$, choose $\sigma \in S_4$ with $\sigma(0) = i, \sigma(3) = j$; in the fixed-vertex graph $X_\sigma \in \operatorname{supp}(f)$, $x_i$ and $x_j$ are the endpoints of $P_\sigma$, $t$ is adjacent to $x_i$ in $J_{X_\sigma}$, and $b_{X_\sigma}(x_i) = 1 + c$, so component regularity of $J_{X_\sigma}$ gives $\deg_J(t) + 1 + \mathbf{1}_{\{j \in I(t)\}} = 1 + c$, forcing $|I(t)| \in \{1, 4\}$.
   - *Step 2.2 (elimination of $|I(t)| = 4$):* Identical to Paper #22 Step 2.2 (using item 3 for the Vacancy-Clique Theorem on $C_{\mathrm{dist}}(K')$ and Lemma B1 to form $X_1 = (a_0\; t) \cdot X \in \operatorname{supp}(g_K)$ with $a_0 \in T(X_1), b_1 \in B_1(X_1), b_3 \in B_3(X_1)$), concluding by applying **fixed-vertex `(SPS-4)`** to $P$ in $X_1$ with $\sigma(0) = 1, \sigma(3) = 3$: in $X_2 := (X_1 - E(P)) + P_\sigma \in \operatorname{supp}(f)$, both $x_1$ and $x_3$ lie in $M(X_2)$, so $(a_0, w, b_1, x_1)$ and $(a_0, w, b_3, x_3)$ are two distinct shortest $3$-bridges of $X_2$ sharing interior vertex $w$, contradicting item 1!
   - *Step 2.3 (elimination of $|I(t)| = 1$):* For $t \in T_0$, $s \in N_J(t)$, and every $E = \{i, j\} \in \binom{\{0,1,2,3\}}{2}$, choose $\sigma \in S_4$ with $\{\sigma(0), \sigma(3)\} = E$; in $X_\sigma$, $ts \in E(J_{X_\sigma})$ gives $b_{X_\sigma}(t) = b_{X_\sigma}(s)$, forcing $I(s) = I(t) = \{0\}$ and $c \le c - 1$, contradiction!
   - *Step 2.4:* `(RB)` + Step 2.3 eliminates edges inside $A(P)$, yielding $C_{\mathrm{dist}}(K_P) = \varnothing$, $D_* \ge 3$, and pairwise vertex-disjointness of all $\mu_3$ shortest $3$-bridges.
5. **Universal separations, no-teleportation, bridge separation $\ge D_* + 2$, and isolated $(3, 4)$-exchange (Paper #22 Thm 3):**
   - Theorem 3.1 (`(A2a)`–`(A2b)`) and Lemma 3.A ($\operatorname{dist}_X(V(P), V(Q)) \ge D_* + 1$) use only `(RB)`, fixed-vertex `(SPS)`, and item 4.
   - Theorem 3.2 ($R_y(X, P, v) = R_y^{\mathrm{iso}}(X, P, v) = \{t^*\} \ne \varnothing$): in Paper #22 Step 3.3, replace $X_\sigma$ by the fixed-vertex `(SPS-4)` graph `(12)`! For every $\sigma \in S_4$, $X_\sigma \in \operatorname{supp}(f)$ preserves $K, T, u, v, y, vy, A_y, R_y, R_y^{\mathrm{iso}}$, and all $\mu_3 - 1$ exterior bridges, while attaching $B_{\sigma(0)}, B_{\sigma(1)}, B_{\sigma(2)}, B_{\sigma(3)}$ to the consecutive vertices $x_{\sigma(0)}, x_{\sigma(1)}, x_{\sigma(2)}, x_{\sigma(3)}$ of $P_\sigma$. Global Contraction Theorem 1.3 (no ternarity!) yields $X'_\sigma := X_\sigma - vy + v x_{\sigma(i)} \in \operatorname{supp}(f)$ for some $i \in \{0, 3\}$, and Paper #22 Steps 3.3.3–3.3.4 run verbatim with $(x_{\sigma(0)}, x_{\sigma(1)}, x_{\sigma(2)}, x_{\sigma(3)})$ in place of $(x_0, x_1, x_2, x_3)$!
   - Theorem 3.3 ($\operatorname{dist}_X(V(P), V(Q)) \ge D_* + 2$) and Theorem 3.4 (automatic isolation of minimizing contacts, induced $L_4$, cap $\mu_3 \le \lfloor (q - 2)/2 \rfloor$) use only fixed-vertex `(SPS)`, Global Contraction Theorem 1.3 (existence of $i_0$), item 4, and Theorem 3.2 — zero $\operatorname{Sym}(V)$-invariance and zero ternarity!

This proves Part 2.1(a).

#### 1.3. Non-ternary, symmetry-free proof of Paper #23 Theorem 1 (Part 2.1(b))
Let $(X, P, a, c_0, \Gamma)$ be any minimizing isolated contact ($c_0 \in I_{\mathrm{iso}}(X)$, $\Gamma = (a, u, \dots, z_2, c_1, c_0)$ of length $D_* + 1$). Applying fixed-vertex `(SPS-4)` to $P$ without altering $X - E(P)$ (as in Paper #23 Step 1), assume $P = (x_0, x_1, x_2, x_3)$ with $a = x_0$ and $u \in B_0(P)$. Set $Z_0 := X - c_0 c_1$, $X'_0 := Z_0 + c_0 x_0$, and $X'_3 := Z_0 + c_0 x_3$.

1. **Unique replacement $4$-path $L_4$ without ternarity:** By Global Contraction Theorem 1.3,
   $$
   f(X'_0) + f(X'_3) = -f(X) \ne 0, \tag{13}
   $$
   so at least one of $X'_0, X'_3$ lies in $\operatorname{supp}(f)$. By Part 2.1(a) (Paper #22 Thm 3.2), $R_{c_1}(X, P, c_0) = R_{c_1}^{\mathrm{iso}}(X, P, c_0) = \{c_4\}$ with unique shortest path $Q_0 = (c_1, c_2, c_3, c_4) \subseteq K_P - c_0 c_1$ ($c_4 \in I_{\mathrm{iso}}(X) \setminus \{c_0\}$). In **whichever** $X'_i$ ($i \in \{0, 3\}$) belongs to $\operatorname{supp}(f)$, all $\mu_3 - 1$ exterior bridges $\mathcal{Q}_{\mathrm{ext}} = \mathcal{B}_3(X) \setminus \{P\}$ survive and $Q_0$ is the unique replacement bridge, so $\mathcal{B}_3(X'_i) = \{Q_0\} \sqcup \mathcal{Q}_{\mathrm{ext}}$. Setting $L_4 := (c_0, c_1, c_2, c_3, c_4)$, $V_0 := V(P) \sqcup V(L_4)$, and $H_{\mathrm{ext}} := X - E(P) - E(L_4)$, $V_0$ is independent in $H_{\mathrm{ext}}$ with $d_{H_{\mathrm{ext}}}(w) = k$ for all $w \in V_0$ (identical to Paper #23 Step 1.1.4).

2. **Elimination of ternarity at $Z''$ and proof that $z_2 \ne c_2$:** Set $Q_0^{(1)} := (c_2, c_3, c_4, c_1)$ and form the $(m - 1)$-edge card
   $$
   Z'' := H_{\mathrm{ext}} + P + Q_0^{(1)}.
   $$
   Observe that for **each** $i \in \{0, 3\}$, setting $X''_i := Z'' + c_0 x_i = (X'_i - c_1 c_2) + c_4 c_1$, fixed-vertex `(ROT)` on $Q_0$ (`TWO_PATH_EXCHANGE_ERC.md` Step 1.1 eq. `(1)`, valid for every $f$ satisfying `(SK3)` whether $f(X'_i)$ is zero or nonzero!) gives
   $$
   f(Z'' + c_0 x_i) = -f(Z_0 + c_0 x_i) = -f(X'_i) \qquad (i \in \{0, 3\}).
   $$
   *(Explicit check of the zero case: if $f(X'_i) = 0$ yet $f(X''_i) \ne 0$, then $Q_0^{(1)} \in \mathcal{B}_3(X''_i)$, so applying `(ROT)` backward to $Q_0^{(1)}$ in $X''_i$ by deleting $c_4 c_1$ forces $f(X'_i) = -f(X''_i) \ne 0$, contradiction.)*
   Summing over $i \in \{0, 3\}$ and substituting `(13)` gives
   $$
   f(Z'' + c_0 x_0) + f(Z'' + c_0 x_3) = -\big(f(X'_0) + f(X'_3)\big) = +f(X) \ne 0! \tag{14}
   $$
   Exactly as in Paper #23 Step 1.2.1 (using only constant $\mu_3$ and `(A3)` from Part 2.1(a)), every exterior completion $Z'' + c_0 s$ ($s \in V_\delta(Z'') \setminus \{x_0, x_3, c_1, c_2\}$) satisfies $f(Z'' + c_0 s) = 0$. Therefore `(ED)` at $Z''$ together with `(14)` yields
   $$
   f(Z'' + c_0 c_2) + f(Z'' + c_0 c_1) = -\big(f(Z'' + c_0 x_0) + f(Z'' + c_0 x_3)\big) = -f(X) \ne 0,
   $$
   so **at least one** of $Y_1 := Z'' + c_0 c_2$ and $Y_2 := Z'' + c_0 c_1$ belongs to $\operatorname{supp}(f)$ — completely without ternarity! The exact distance-$< D_*$ contradiction of Paper #23 Step 1.2.1 immediately proves **$z_2 \ne c_2$**.

3. **Forced vanishing of $f(Z_0 + c_0 x_3) = 0$ over $\mathbb{R}$ and $BKG(7, 3)$ mobility:** Take any $i \in \{0, 3\}$ with $X'_i \in \operatorname{supp}(f)$. Since $z_2 \ne c_2$ and $L_4$ is chordless, $z_2 \in A(Q_0; X'_i)$ (attached to $c_1$). By the exact same argument as Paper #23 Step 1.2.2, $R_1 := (c_1, z_2, \dots, u)$ avoids $V(Q_0) \setminus \{c_1\}$, so $R := (x_0, u, \dots, z_2, c_1) \subseteq H_{\mathrm{ext}}$ has length $D_*$ with all internal vertices in $V \setminus (V_0 \cup U_{\mathrm{ext}})$. Now if $i = 3$ were supported ($X'_3 \in \operatorname{supp}(f)$), then in $K' := X'_3 - V(Q_0)$ we have $z_2 \in A(Q_0; X'_3)$ and $x_0 \in T_{Q_0}(X'_3)$ joined by $(z_2, \dots, u, x_0) \subseteq K'$ of length $D_* - 1 < D_*$, contradicting `(1)`. Hence **$f(Z_0 + c_0 x_3) = 0$**, and `(13)` immediately forces **$f(Z_0 + c_0 x_0) = -f(X) \ne 0$**, proving `(3)` over $\mathbb{R}$!

   The rest of Paper #23 Step 1 (exterior-completion exclusion across all $315$ `(MASTER)` card types, odd-cycle inversion yielding `(MASTER)`, the linear $6$-equation deduction killing Type-`11` and Type-`00` and propagating $\alpha(A) = \pm \beta(B) = \pm f(X) \ne 0$ across the connected bipartite Kneser graph $BKG(7, 3)$, and General Directional Uniqueness) is $100\%$ $\mathbb{R}$-linear and uses zero $\operatorname{Sym}(V)$-invariance or ternarity! This proves Part 2.1(b).

#### 1.4. Proof of the Mobile-Block Exterior Distance Wall `(V.2)` (Part 2.1(c))
Keep the setting of Part 2.1(b) ($a = x_0, u \in B_0(P), v = c_0, b = c_1, v' = c_4, U = V_0 \setminus \{x_0, b\}$). Fix any mobile block $B_i(P)$ ($i \in \{1, 2, 3\}$, so **$x_i \in U$**), any $p \in B_i(P) = N_{H_{\mathrm{ext}}}(x_i)$ (note $p \notin V_0$), and any $\ell_0 \in V(L_4) = \{v, b, c_2, c_3, v'\}$.

Let $\gamma$ be a shortest $\ell_0$–$p$ path in $K_P = (H_{\mathrm{ext}} - V(P)) + L_4$ (if none exists, $\operatorname{dist}_{K_P}(\ell_0, p) = +\infty \ge D_* + 1$). Let $\ell \in V(L_4)$ be the **last** vertex of $V(L_4)$ along $\gamma$ starting from $\ell_0$. Since $\gamma \subseteq K_P$ avoids $V(P)$ and no vertex of the suffix $\gamma' := \gamma[\ell \to p]$ after $\ell$ lies in $V(L_4)$, we have $\gamma' \subseteq H_{\mathrm{ext}} - (V_0 \setminus \{\ell\})$, and $\gamma' + p x_i$ is a simple path in $H_{\mathrm{ext}}$ from $\ell$ to $x_i$ whose internal vertices all lie outside $V_0$:
- **Case 1 ($\ell = b$):** Pick any $3$-subset $B \subset U$ containing $x_i$ ($|U| = 7 \ge 3$). By Part 2.1(b) (Type-`10` mobility on $BKG(7, 3)$), there exists a supported graph $Y_1 = H_{\mathrm{ext}} + Q' + L' \in \operatorname{supp}(f)$ whose active shortest $3$-bridge $Q'$ has $V(Q') = \{b\} \cup B \supseteq \{b, x_i\}$. Since $\gamma' + p x_i \subseteq H_{\mathrm{ext}} \subseteq Y_1 - E(Q')$ joins the two distinct vertices $b, x_i \in V(Q')$ with all internal vertices outside $V_0 \supseteq V(Q')$, Same-Bridge Exterior Separation `(A2a)` in $(Y_1, Q')$ gives $|E(\gamma')| + 1 = |E(\gamma' + p x_i)| \ge D_* + 2$.
- **Case 2 ($\ell \in V(L_4) \setminus \{b\} \subset U$):** Since $\ell$ and $x_i$ are two distinct elements of $U$, pick any $3$-subset $A \subset U$ containing $\{\ell, x_i\}$. By Part 2.1(b) (Type-`01` mobility on $BKG(7, 3)$), there exists $Y_2 = H_{\mathrm{ext}} + P' + L' \in \operatorname{supp}(f)$ whose active shortest $3$-bridge $P'$ has $V(P') = \{x_0\} \cup A \supseteq \{\ell, x_i\}$. Again $\gamma' + p x_i \subseteq H_{\mathrm{ext}} \subseteq Y_2 - E(P')$ joins $\ell, x_i \in V(P')$ with all internal vertices outside $V_0 \supseteq V(P')$, so `(A2a)` in $(Y_2, P')$ gives $|E(\gamma')| + 1 \ge D_* + 2$.

In both cases $|E(\gamma)| \ge |E(\gamma')| \ge D_* + 1 \ge 4$, proving `(V.2)` (and since $K_P - vb \subseteq K_P$, $\operatorname{dist}_{K_P - vb}(b, p) \ge \operatorname{dist}_{K_P}(b, p) \ge 4$). This completes Theorem 2.1. $\square$

---

### Step 2. Proof of Theorem 2.2 (Tight Signed-Core Closure at $q = \delta + 1$ under `(SK3-CONST)`)

Suppose for contradiction that a nonzero real signed kernel $f$ satisfies `(SK3-CONST)` with $q = \delta + 1$ (so $t = q - 2 = \delta - 1 = k \ge 1$).
- **Case $\delta = 2, q = 3$ ($k = t = 1$):** By Theorem 2.1(a), the sharp bridge cap gives $1 \le \mu_3 \le \lfloor (q - 2)/2 \rfloor = \lfloor 1/2 \rfloor = 0$, immediate contradiction!
- **Case $\delta \ge 3, q = \delta + 1$ ($k = t \ge 2$):** By Theorem 2.1(a)–(c), pick a minimizing witness $(X, P, u, v)$ achieving $D_* \ge 3$ with $P = (x_0, x_1, x_2, x_3)$ — applying fixed-vertex `(SPS-4)` to $P$ if necessary so that $u \in B_0(P)$, and noting $v \in I_{\mathrm{iso}}(X)$ automatically by Theorem 2.1(a) — with shortest path $R_0 = (v, b, z_2, \dots, u) \subseteq K_P$ of length $D_*$ and unique replacement $4$-path $L_4 = (v, b, c_2, c_3, v') \subseteq K_P$ ($v' \in T_P \setminus \{v\}$). Write $K := K_P$, $B_i := B_i(P)$ ($|B_i| = k$), and $T := T_P$ ($|T| = k$).

  Freeze $K, P$, and the three blocks $(B_0, B_2, B_3)$, leaving $S := B_1 \sqcup T$ ($|S| = 2k$) mobile, and define $h : \binom{S}{k} \to \mathbb{R}$ by
  $$
  h(B) := g_K\big(B_0,\; B,\; B_2,\; B_3;\; S \setminus B\big) \qquad \Big(B \in \binom{S}{k}\Big).
  $$
  By `(RB)` at role $1$ (valid under `(SK3)` with zero $\operatorname{Sym}(V)$-invariance), $\sum_{x \in S \setminus A} h(A \cup \{x\}) = 0$ for every $A \in \binom{S}{k - 1}$. By Complementary $k$-Set Parity on a $2k$-set (`TWO_PATH_EXCHANGE_ERC.md` Lemma 2.1, purely real-linear), $h(S \setminus B) = (-1)^k h(B)$ for every $B \in \binom{S}{k}$. Taking $B = B_1$ gives
  $$
  h(T) = (-1)^k h(B_1) = (-1)^k f(X) \ne 0.
  $$
  Now apply `(RB)` at role $1$ with $A := T \setminus \{v\} \in \binom{S}{k - 1}$ (releasing $v$ from the swapped state $X^{\mathrm{swap}} := (B_0, T, B_2, B_3; B_1)$):
  $$
  h(T) + \sum_{p \in B_1} h\big((T \setminus \{v\}) \cup \{p\}\big) = 0. \tag{15}
  $$
  Since $h(T) \ne 0$, some $p \in B_1$ satisfies $h((T \setminus \{v\}) \cup \{p\}) \ne 0$, giving a supported graph
  $$
  Y_p := \big(B_0,\; (T \setminus \{v\}) \cup \{p\},\; B_2,\; B_3;\; (B_1 \setminus \{p\}) \cup \{v\}\big) \in \operatorname{supp}(g_K) \subseteq \operatorname{supp}(f).
  $$
  Inspect $(Y_p, P, u, v)$: $Y_p$ has the exact same complement $K = Y_p - V(P)$, still has $u \in B_0(P; Y_p) \subseteq A(P; Y_p)$ (since $B_0$ was frozen), and has $v \in T_P(Y_p) = (B_1 \setminus \{p\}) \cup \{v\}$ with the exact same shortest path $R_0 = (v, b, \dots, u) \subseteq K$ of length $D_*$. Hence $(Y_p, P, u, v)$ is a minimizing witness achieving $D_*$ with first edge $vb$. By Theorem 2.1(a) (Paper #22 Theorem 3.2), the replacement set
  $$
  R_b(Y_p, P, v) = \big\{w \in T_P(Y_p) \setminus \{v\} : \operatorname{dist}_{K - vb}(b, w) = 3\big\}
  $$
  must be **nonempty**. However, $T_P(Y_p) \setminus \{v\} = B_1 \setminus \{p\} \subseteq B_1$, and by `(V.2)` (Theorem 2.1(c)), **every** $w \in B_1$ satisfies $\operatorname{dist}_{K - vb}(b, w) \ge 4 > 3$, forcing $R_b(Y_p, P, v) = \varnothing$ — contradiction!

Thus no `(SK3-CONST)` kernel exists at $q = \delta + 1$. $\square$

---

### Step 3. Proof of Theorem 1 (Box 1 Transfer Audit & Complete Closure of `(SK3-SINGLE)` and Connected Bidegreed Box 1 High Cores)

#### 3.1. Proof of Part 1.1 (Exact Box 1 Transfer Audit)
Let $(G, H)$ be a hypothetical ERC rival pair in Box 1 ($L(G) = \varnothing \iff \delta(C) = r \ge d + 2 \ge 3$ by `ZERO_FLOOR_AND_D1_MULTIGRAPH_ERC.md` Cor. 1b), with labeled copy $G = C \cup A_0$ on $V = M \sqcup V(C)$ and $f_C(Y) := f_{G, H}(Y \cup A_0)$.

- **Proof of (a):** By `STAR_FIBER_ERC.md` lines 231–239 (and `GENERAL_HIGH_CORE_ERC.md` Step 1.2): $M(G)$ and $M(H)$ are independent, deleting any of the $d|M| \ge 1$ selected edges produces a card whose unique degree-$(d-1)$ vertex and $|M|-1$ degree-$d$ vertices identify $M = V_{\le d}$ canonically and recover $C = D - M$, forcing $C_H \cong C_G =: C$. For any $Y \in \operatorname{supp}(f_C)$, $X := Y \cup A_0 \in \mathcal{L}(G) \sqcup \mathcal{L}(H)$ has $d_X(u) = d$ for all $u \in M$; since $|M(X)| = |M|$ and $\delta(X) = d$, we get $M(X) = M$ and hence $Y = X - M \cong C$, proving $\operatorname{supp}(f_C) \subseteq \mathcal{L}(C)$. Also $f_C(C) = f_{G, H}(G) = 1/|\mathcal{L}(G)| > 0$. For any $R_C \in \mathcal{G}_{|E(C)| - 1}(V(C))$ admitting some $Y_0 \supset R_C$ in $\operatorname{supp}(f_C)$, we have $Y_0 \cong C$ so $\delta(Y_0) = r \ge d + 2$, whence every vertex of $V(C)$ has degree $\ge r - 1 \ge d + 1$ in $R := R_C \cup A_0$; no completion $R + e \in \operatorname{supp}(f_{G, H})$ can add an edge incident to $M$ (else $|M(R + e)| < |M|$), so $\sum_{Y \supset R_C} f_C(Y) = \sum_{X \supset R} f_{G, H}(X) = 0$, proving `(ED)` on $V(C)$. Since every $Y \in \operatorname{supp}(f_C)$ is isomorphic to $C$, every graph isomorphism invariant — in particular $\rho(Y) = \rho(C)$, $\operatorname{girth}(Y) = \operatorname{girth}(C)$, $\mu_\rho(Y) = \mu_\rho(C)$, and $J_Y \cong J_C$ — is strictly constant across $\operatorname{supp}(f_C)$.

- **Proof of (b):** For any $\pi \in \operatorname{Aut}_C(A_0)$, pick $\tau \in \operatorname{Sym}(M)$ with $(\tau, \pi) \in \operatorname{Aut}(A_0)$; by $\operatorname{Sym}(V)$-invariance of $f_{G, H}$,
  $$
  f_C(\pi(Y)) = f_{G, H}\big(\pi(Y) \cup A_0\big) = f_{G, H}\big((\tau, \pi)(Y \cup A_0)\big) = f_{G, H}(Y \cup A_0) = f_C(Y).
  $$
  Conversely, suppose any nonzero `(ED)` kernel $g$ on $\mathcal{G}_{m'}(V')$ ($m' \ge 1$) with $\operatorname{supp}(g) \subseteq \mathcal{L}(C)$ were $\operatorname{Sym}(V')$-invariant. Since $\operatorname{Sym}(V')$ acts transitively on $\mathcal{L}(C)$, $g$ would take a single nonzero constant value $c = g(C) \ne 0$ on all of $\mathcal{L}(C)$. Pick any $e \in E(C)$; then $\sum_{Y \supset C - e} g(Y) = c \cdot |\{Y \in \mathcal{L}(C) : Y \supset C - e\}| \ne 0$ (as $C$ itself is one such graph), contradicting `(ED)`! Hence $f_C$ is **never** $\operatorname{Sym}(V(C))$-invariant.

- **Proof of (c):** Suppose $C$ is connected and $\{r, r+1\}$-bidegreed ($M_C \ne \varnothing, L_C \ne \varnothing$). By `STAR_FIBER_ERC.md` Corollary 4 (which applies directly to $f_C$), $M_C$ is independent, $q_C = |M_C| \ge r + 1 \ge 4$, and $\rho(C) \in \{3, 5, 7, \dots\}$ is finite and odd. By `TWO_PATH_EXCHANGE_ERC.md` Theorem 1.1 (which requires only `(ED)` with independent $M$, common $q_C$, and common odd $\rho$ — no $\operatorname{Sym}(V(C))$-invariance and no girth hypothesis!), $\rho(C) \ge 5$ forces $f_C \equiv 0$, contradiction; hence **$\rho(C) = 3$**!
  - **Self-contained 10-line proof that $\operatorname{girth}(C) \ge 5$:** Suppose for contradiction that $C$ contains a cycle of length $3$ or $4$, and let $L := \min\{\operatorname{dist}_C(M_C, V(\Gamma)) : \Gamma \text{ is a } 3\text{- or } 4\text{-cycle in } C\} < \infty$ (finite since $C$ is connected and $M_C \ne \varnothing$).
    - *Case $L = 0$:* Some $u \in M_C$ lies on a $3$-cycle $(u, a, b)$ or $4$-cycle $(u, a, w, b)$ in $C$. Apply `STAR_FIBER_ERC.md` Theorem 3 to $f_C$ at $u \in M_C$ (setting $B_u := N_C(u) \subseteq L_C$, $K_u := C - \{ub : b \in B_u\}$): the residual proximity graph $J_u$ on $(M_C \setminus \{u\}) \cup B_u$ has **no edge inside $B_u$**. If $(u, a, b)$ is a $3$-cycle, then $a, b \in B_u$ and the length-$1 < 3$ path $(a, b)$ in $K_u - u = C - u$ gives $ab \in E(J_u)$ inside $B_u$, contradiction. If $(u, a, w, b)$ is a $4$-cycle, then $a, b \in B_u$ are distinct; $w \notin M_C$ (else $(u, a, w)$ violates $\rho(C) = 3$) and $w \notin B_u$ (else $(u, a, w)$ is a $3$-cycle through $u$, just excluded); hence $w \in L_C \setminus B_u$ has $d_{K_u}(w) = r + 1$, so $(a, w, b) \subseteq K_u - u$ is a length-$2 < 3$ path with internal vertex of degree $r + 1$ in $K_u$, giving $ab \in E(J_u)$ inside $B_u$, contradiction!
    - *Case $L \ge 1$:* Let $\Gamma$ be a $3$- or $4$-cycle in $C$ and $(u_0, u_1, \dots, u_L)$ a shortest path from $M_C$ to $V(\Gamma)$ ($u_0 \in M_C, u_L \in V(\Gamma), u_1, \dots, u_L \in L_C, u_0 \notin V(\Gamma)$). Delete $u_0 u_1$ from $C$: in $C - u_0 u_1$, $u_0$ is the unique vertex of degree $r - 1$, $V_r(C - u_0 u_1) = \{u_1\} \sqcup (M_C \setminus \{u_0\})$, and all remaining vertices have degree $r + 1$. Since $f_C(C) \ne 0$, `(ED)` yields a completion $Y = (C - u_0 u_1) + u_0 t \in \operatorname{supp}(f_C)$ with $t \in M_C \setminus \{u_0\}$. Because $u_0 \notin V(\Gamma)$, $u_0 u_1 \notin E(\Gamma)$, so $\Gamma \subseteq Y$ survives intact while $(u_1, \dots, u_L) \subseteq Y$ joins $u_1 \in M(Y)$ to $u_L \in V(\Gamma)$ at length $L - 1$. Since $Y \cong C$, this contradicts minimality of $L$!
    Thus **$\operatorname{girth}(C) \ge 5$**.
  - **3-line proof of exact ternarity ($|\mathcal{L}(G)| = |\mathcal{L}(H)|$):** Pick any shortest $3$-bridge $P = (x_0, x_1, x_2, x_3)$ of $C$ (which exists since $\rho(C) = 3$). By fixed-vertex `(ROT)` (`TWO_PATH_EXCHANGE_ERC.md` Step 1.1 eq. `(1)`), setting $C' := C - x_0 x_1 + x_0 x_3$, we have $f_C(C') = -f_C(C) = -1/|\mathcal{L}(G)| < 0$. By `(2)`, the unique negative nonzero value taken by $f_C$ is $-1/|\mathcal{L}(H)|$, forcing $|\mathcal{L}(H)| = |\mathcal{L}(G)|$ and $\tilde{f}_C(Y) := |\mathcal{L}(G)| f_C(Y) \in \{-1, 0, +1\}$.

  Therefore $f_C$ satisfies `(SK3-SINGLE)` (and hence `(SK3-CONST)`).

#### 3.2. Proof of Part 1.2 (Unconditional Vanishing of Every `(SK3-SINGLE)` Kernel)
Suppose for contradiction that a nonzero `(ED)` kernel $f : \mathcal{G}_{|E(C)|}(V(C)) \to \mathbb{R}$ satisfies $\operatorname{supp}(f) \subseteq \mathcal{L}(C)$ for a connected $\{\delta, \delta+1\}$-bidegreed graph $C$ ($\delta \ge 2$, $M(C), L(C) \ne \varnothing$).
1. **Automatic `(SK3-CONST)`:** Pick $C_0 \in \operatorname{supp}(f)$ and relabel $C_0$ as $C$ so that $f(C) \ne 0$. Since $C$ is connected and strictly $\{\delta, \delta+1\}$-bidegreed with $\delta \ge 2$, we have $|V(C)| \ge 4$ and $|E(C)| \ge 5$, so `STAR_FIBER_ERC.md` Theorems 1–3 (Steps 2–5, valid for all $\delta \ge 2$ without $\operatorname{Sym}(V)$), `MINPATH_PARITY_ERC.md` Steps 2–4 (Layer-1 Remark, valid for $q_C \ge 3$), `TWO_PATH_EXCHANGE_ERC.md` Theorem 1.1, and the 10-line girth proof in Part 1.1(c) (which used only `(ED)` and $\operatorname{supp}(f) \subseteq \mathcal{L}(C)$) give $M(C)$ independent, $q_C \ge \delta + 1 \ge 3$, $\rho(C) = 3$, and $\operatorname{girth}(C) \ge 5$. And since every $Y \in \operatorname{supp}(f)$ is isomorphic to $C$, $\mu_3(Y) = \mu_3(C) \ge 1$ is strictly constant! Hence $f$ satisfies **`(SK3-CONST)`**.
2. **Importing Theorem 2.1:** By Theorem 2.1(a)–(b) (zero $\operatorname{Sym}(V)$-invariance, zero ternarity), $f$ satisfies `(A1)`, `(A2a)`, `(A2b)`, `(A3)`, `(A4)`, Lemma 1.1, and all four parts of Paper #23 Theorem 1 (disjoint $(3, 4)$-path exchange, `(MASTER)`, $BKG(7, 3)$ seven-site mobility, and General Directional Uniqueness).
3. **Single-Class Endpoint-Balance Lemma (zero $\operatorname{Sym}(V)$-invariance!):** With the fixed global integer $D_* \ge 3$ of `(1)`, define for every $Y \in \operatorname{supp}(f)$ and $p \in U_{\mathrm{br}}(Y)$
   $$
   m_Y(p) := \Big|\big\{\text{simple paths in } Y \text{ of length } D_* + 1 \text{ from } p \text{ to a vertex of } I_{\mathrm{iso}}(Y)\big\}\Big|, \qquad \Psi(Y) := \sum_{p \in \partial U_{\mathrm{br}}(Y)} m_Y(p).
   $$
   Because $\mathcal{B}_3(Y), U_{\mathrm{br}}(Y), \partial U_{\mathrm{br}}(Y), I_{\mathrm{iso}}(Y)$ are graph-isomorphism covariant and $D_*$ is a fixed integer, $\Psi$ is a graph isomorphism invariant ($Y_1 \cong Y_2 \implies \Psi(Y_1) = \Psi(Y_2)$). Fix any $Y \in \operatorname{supp}(f)$ and any $P = (x_0, x_1, x_2, x_3) \in \mathcal{B}_3(Y)$. For **every** $\sigma \in S_4$, fixed-vertex `(SPS-4)` yields $Y_\sigma := (Y - E(P)) + P_\sigma \in \operatorname{supp}(f) \subseteq \mathcal{L}(C)$, which immediately forces **$Y_\sigma \cong C \cong Y$** and hence **$\Psi(Y_\sigma) = \Psi(Y)$**! As in Paper #23 Step 2 (using only `(A1)` and Lemma 1.1), $U_{\mathrm{br}}(Y_\sigma) = U_{\mathrm{br}}(Y)$, $I_{\mathrm{iso}}(Y_\sigma) = I_{\mathrm{iso}}(Y)$, and every simple path of length $D_* + 1$ from any $p \in U_{\mathrm{br}}(Y)$ to $I_{\mathrm{iso}}(Y)$ avoids all edges of $E(P) \cup E(P_\sigma)$, giving $m_{Y_\sigma}(p) = m_Y(p)$ for all $p \in U_{\mathrm{br}}(Y)$. Canceling $\sum_{p \in \partial U_{\mathrm{br}}(Y) \setminus \{x_0, x_3\}} m_Y(p)$ yields
   $$
   m_Y(x_{\sigma(0)}) + m_Y(x_{\sigma(3)}) = m_Y(x_0) + m_Y(x_3) \qquad (\forall\, \sigma \in S_4),
   $$
   and hence $m_Y(x_0) = m_Y(x_1) = m_Y(x_2) = m_Y(x_3)$.
4. **Exchange-System Growth Closure:** Paper #23 Step 3 (construction of $h$-stage exchange systems $\mathcal{E}_h$ for all $h \ge 1$) depends strictly on `(A1)`–`(A4)`, Lemma 1.1, Paper #23 Theorem 1, and Endpoint Balance — never on $\operatorname{Sym}(V)$-invariance or two-orbit support! Running Paper #23 Step 3 verbatim produces $|V(C)| \ge 4 + 5h$ for every $h \ge 1$, contradicting finiteness of $V(C)$! Hence $f \equiv 0$.

#### 3.3. Proof of Corollary 1.3
- **(i) Box 1:** Suppose $G$ admits a nonisomorphic edge-deck rival $H$. Since $L(G) = \varnothing$ (or $\delta(C) \ge d + 2$), `ZERO_FLOOR_AND_D1_MULTIGRAPH_ERC.md` Corollary 1b forces $C \ne \varnothing$ and $r := \delta(C) \ge d + 2 \ge 3$. If $C = G - M$ is $r$-regular, then $M_C = V(C)$ is not independent, closed by `GENERAL_HIGH_CORE_ERC.md` Corollary 1. If $C$ is connected and strictly $\{r, r+1\}$-bidegreed ($M_C \ne \varnothing, L_C \ne \varnothing$), then Part 1.1 produces a nonzero `(SK3-SINGLE)` kernel $f_C$ supported on $\mathcal{L}(C)$, contradicting Part 1.2!
- **(ii) Simple $d = 1$ Pure Bipartite Box 2A:** By `ZERO_FLOOR_AND_D1_MULTIGRAPH_ERC.md` Theorem 3 (eq. `(M1)` and Step 3 line 179), if $G$ admits a rival $H \not\cong G$ and $\mathcal{B}$ is simple, connected, and $\{r, r+1\}$-bidegreed ($r \ge 3$), then $F_{\mathcal{B}}$ defines a nonzero `(ED)` kernel on simple graphs on $Z_0$ with $\operatorname{supp}(F_{\mathcal{B}}) \subseteq \mathcal{L}(\mathcal{B})$ (if $\mathcal{B}$ is $r$-regular, closed by Theorem 2.2 of that paper; if strictly $\{r, r+1\}$-bidegreed, it contradicts Part 1.2!). $\square$

---

### Step 4. Proof of Theorem 3 (Support-Implication Collapse & Multi-Block Modules)

#### 4.1. Proof of Part 3.1 (Single-Block Collapse)
Let $k \ge 1, t \ge k, N = k + t$, and let $\vec{E}$ be a loopless directed graph on $[N]$ with target set $R := R(\vec{E})$ ($|R| = r$) and $U := [N] \setminus R$ ($|U| = N - r$).

1. **Proof of `(6)` ($\mathcal{M}(N, k; \vec{E}) = \mathcal{H}_{U, k}$):**
   - *($\supseteq$):* Every $P \in \mathcal{H}_{U, k} \subseteq \mathcal{V}_{U, k} \subseteq \mathcal{V}_{N, k}$ involves only variables $\{z_u : u \in U\}$, so $D_{[N]} P = D_U P = 0$, and for every $(v \to v') \in \vec{E}$ we have $v' \in R$, whence $[z^B] P = 0$ for every $B \ni v'$ (a fortiori whenever $v \notin B$ and $v' \in B$). Thus $\mathcal{H}_{U, k} \subseteq \mathcal{M}(N, k; \vec{E})$.
   - *($\subseteq$):* Let $P \in \mathcal{M}(N, k; \vec{E})$ and fix any target $v' \in R$, witnessed by an incoming edge $(v \to v') \in \vec{E}$ ($v \ne v'$). Decompose $P$ with respect to $z_v, z_{v'}$:
     $$
     P = z_v z_{v'} A + z_v B + z_{v'} C + E,
     $$
     where $A, B, C, E$ are squarefree polynomials in $\{z_w : w \in [N] \setminus \{v, v'\}\}$. The support implication $(v \to v')$ asserts identically **$C = 0$**. Putting $D' := D_{[N] \setminus \{v, v'\}}$, the harmonic equation $0 = D_{[N]} P = (\partial_{z_v} + \partial_{z_{v'}} + D') P$ expands to
     $$
     0 = (B + D' E) + z_v (A + D' B) + z_{v'} A + z_v z_{v'} (D' A).
     $$
     Because $A, B, E$ do not involve $z_v$ or $z_{v'}$, extracting the coefficient of $z_{v'}$ immediately forces **$A = 0$**! Combined with $C = 0$, we obtain $\partial_{z_{v'}} P = z_v A + C = 0$. Since this holds for every $v' \in R$, $P$ is independent of $\{z_{v'} : v' \in R\}$, i.e., $P \in \mathcal{V}_{U, k}$ and $D_U P = D_{[N]} P = 0$, proving $P \in \mathcal{H}_{U, k}$.

2. **Proof of (b) and (c) (Exact Dimension, Stabilizer Module, and Sharp Threshold):**
   Set $b := |U| = N - r = k + t - r$.
   - If $r \ge t - k + 1$, then $b \le 2k - 1$. If $b < k$, then $\mathcal{V}_{U, k} = \{0\}$ trivially. If $k \le b \le 2k - 1$, then $2k - b \ge 1$, so by Boolean Hard Lefschetz (`STAR_FIBER_ERC.md` Lemma A with $a = k, e = 1 \le 2k - b$), $D_U : \mathcal{V}_{U, k} \to \mathcal{V}_{U, k - 1}$ is **injective**, forcing $\mathcal{H}_{U, k} = \{0\}$!
   - If $r \le t - k$, then $b \ge 2k$, so $2(b - (k - 1)) - b = b - 2k + 2 \ge 2 > 0$. By Boolean Hard Lefschetz applied to the adjoint (equivalently, $U_U : \mathcal{V}_{U, k - 1} \to \mathcal{V}_{U, k}$ is injective since $2(k - 1) + 1 = 2k - 1 < b$, and $D_U = U_U^\top$ in the standard orthonormal monomial basis $\{e_S\}$ of $\mathcal{V}_{U, \bullet}$), $D_U : \mathcal{V}_{U, k} \to \mathcal{V}_{U, k - 1}$ is **surjective**! Therefore
     $$
     \dim \mathcal{H}_{U, k} = \dim \mathcal{V}_{U, k} - \dim \mathcal{V}_{U, k - 1} = \binom{b}{k} - \binom{b}{k - 1} = \frac{b - 2k + 1}{b - k + 1}\binom{b}{k} = \frac{t - k - r + 1}{t - r + 1}\binom{k + t - r}{k} > 0.
     $$
   - Because every $\sigma \in \operatorname{Stab}_{S_N}(\vec{E})$ preserves the in-degree of every vertex, it stabilizes $R = R(\vec{E})$ and $U = [N] \setminus R$ setwise; thus $\operatorname{Stab}_{S_N}(\vec{E}) \le \operatorname{Sym}(U) \times \operatorname{Sym}(R)$, and since $\mathcal{H}_{U, k} \cong S^{(b - k, k)} = S^{(t - r, k)}$ as a $\operatorname{Sym}(U)$-module while $\operatorname{Sym}(R)$ acts trivially on polynomials independent of $\{z_{v'} : v' \in R\}$, we obtain $\mathcal{M}(N, k; \vec{E}) \cong \operatorname{Res}(S^{(t - r, k)} \boxtimes \mathbf{1}_R)$.

#### 4.2. Proof of Part 3.2 (Multi-Block `(RB)` Collapse)
Let $g \in \mathcal{M}_m(k, t; \vec{E})$ on $W$ ($|W| = mk + t$), and fix any target $v' \in R(\vec{E})$ witnessed by $(v \to v') \in \vec{E}$ ($v \ne v'$). We claim that $g(B_1, \dots, B_m; T) = 0$ for every ordered partition $\pi = (B_1, \dots, B_m; T)$ with **$v' \notin T$**:
- **Case 1 ($v \in T$):** Direct violation of `(8)` ($v \in T, v' \notin T$), so $g(\pi) = 0$.
- **Case 2 ($v \in B_i$ and $v' \in B_j$ with $i \ne j$):** Apply `(RB)` at slot $i$ with $B_i^- := B_i \setminus \{v\}$ (fixing all other blocks, in particular keeping $v' \in B_j$ fixed):
  $$
  g(\pi) + \sum_{w \in T} g\Big(\dots,\; B_i^- \cup \{w\},\; \dots;\; (T \setminus \{w\}) \cup \{v\}\Big) = 0.
  $$
  In **every** summand $w \in T$, the new residual set $(T \setminus \{w\}) \cup \{v\}$ contains $v$ while $v'$ remains in $B_j$ (hence $v' \notin T^{\mathrm{new}}$), violating `(8)`! Thus every $w \in T$ summand vanishes, forcing $g(\pi) = 0$.
- **Case 3 ($v, v' \in B_i$ in the same block):** Freeze all other $m - 1$ blocks $\{B_s : s \ne i\}$, restricting $g$ to a single-block $k$-subset down-kernel $h \in \mathcal{H}_{B_i \sqcup T, k}$ on $B_i \sqcup T$ ($|B_i \sqcup T| = k + t$). Because $v \notin B \iff v \in T(B)$ and $v' \notin B \iff v' \in T(B)$, `(8)` implies $h \in \mathcal{M}(k + t, k; \{v \to v'\})$. By Part 3.1(a), $\partial_{z_{v'}} h = 0$, so $h(B) = 0$ whenever $v' \in B$; in particular $g(\pi) = h(B_i) = 0$!

Since this holds for every $v' \in R(\vec{E})$, every $\pi = (B_1, \dots, B_m; T) \in \operatorname{supp}(g)$ satisfies **$R(\vec{E}) \subseteq T$**. If $r := |R(\vec{E})| > t$, no residual set of size $t$ can contain $R(\vec{E})$, so $\mathcal{M}_m(k, t; \vec{E}) = \{0\} = \mathcal{K}_m(k, t - r)$. If $r \le t$, dropping $R(\vec{E})$ from $T$ maps $\mathcal{M}_m(k, t; \vec{E})$ bijectively onto $\mathcal{K}_m(k, t - r)$ on $W \setminus R(\vec{E})$: for the converse inclusion, given $\tilde{g} \in \mathcal{K}_m(k, t - r)$ extended by zero outside $\{R(\vec{E}) \subseteq T\}$, consider any `(RB)` equation at slot $i$ with frozen blocks $\{B_s : s \ne i\}$ and $(k - 1)$-subset $B_i^-$, setting $S_{\mathrm{rem}} := W \setminus \big((\bigcup_{s \ne i} B_s) \cup B_i^-\big)$:
- if $R(\vec{E})$ intersects $(\bigcup_{s \ne i} B_s) \cup B_i^-$, then every summand violates $R(\vec{E}) \subseteq T$ and vanishes identically;
- otherwise $R(\vec{E}) \subseteq S_{\mathrm{rem}}$, every summand choosing $w \in R(\vec{E})$ into $B_i$ violates $w \in T^{\mathrm{new}} = S_{\mathrm{rem}} \setminus \{w\}$ and vanishes, and the remaining sum over $w \in S_{\mathrm{rem}} \setminus R(\vec{E})$ reproduces the `(RB)` equation of $\tilde{g}$ on $W \setminus R(\vec{E})$ (which equals $0$).

For the sharp threshold `(10)`:
- If $r > t$, we already proved $\mathcal{M}_m(k, t; \vec{E}) = \{0\}$. If $t - k + 1 \le r \le t$ (so $0 \le t' := t - r < k$), freezing any $m - 1$ blocks of $g \in \mathcal{K}_m(k, t')$ leaves a $1$-block harmonic function in $\mathcal{H}_{k + t', k} = \{0\}$ (Part 3.1, as $k + t' \le 2k - 1$), forcing $g \equiv 0$.
- If $r \le t - k$ ($t' := t - r \ge k$), then $|W \setminus R(\vec{E})| = mk + t' \ge (m + 1)k$. Pick $k$ pairwise disjoint $(m + 1)$-subsets $C_1, \dots, C_k \subseteq W \setminus R(\vec{E})$ (each linearly ordered), leaving $Z := (W \setminus R(\vec{E})) \setminus \bigsqcup_{j=1}^k C_j$ of size $t' - k \ge 0$. Define $g(B_1, \dots, B_m; T') := \prod_{j=1}^k \operatorname{sgn}_{C_j}(b_{1, j}, \dots, b_{m, j}, t_j)$ whenever $|B_i \cap C_j| = 1$ for all $1 \le i \le m, 1 \le j \le k$ (where $\{b_{i, j}\} = B_i \cap C_j$, $\{t_j\} = T' \cap C_j$, and $Z \subseteq T'$), and $g := 0$ otherwise. In any `(RB)` equation at slot $i$ with $(k - 1)$-subset $B_i^-$, either all terms are non-transversal (sum $0$), or $B_i^-$ misses a unique $C_{j_0}$, leaving exactly two elements $x, y \in C_{j_0}$ available in $W \setminus ((\bigcup_{s \ne i} B_s) \cup B_i^-)$ whose swap flips $\operatorname{sgn}_{C_{j_0}}$ and cancels in pairs ($g(\dots, B_i^- \cup \{x\}, \dots) + g(\dots, B_i^- \cup \{y\}, \dots) = 0$). Hence $g \in \mathcal{K}_m(k, t')$ is nonzero with $|\operatorname{supp}(g)| = ((m + 1)!)^k$!

#### 4.3. Proof of Corollary 3.3 (Replacement-Target Capacity Wall)
Fix $(X, P) \in \mathscr{M}$ under `(SK3-CONST)` and fix an arbitrary slot $i \in \{0, 1, 2, 3\}$. On the **original** bridge $P$ and its fixed-$B_i$ $3$-block `(RB)` fiber of $g_{K_P}$, freeze $B_i = B_i(P)$ and vary the other three blocks $(B'_j)_{j \ne i}$ and residual set $T'$ over $W' := \big(\bigsqcup_{j \ne i} B_j(P)\big) \sqcup T_P$ ($|W'| = 3k + t$). Let $v' \in \mathcal{R}(X, P, i)$, witnessed by $u \in B_i(P)$, $v \in T_P$, shortest $v$–$u$ path $(v, b, \dots, u) \subseteq K_P$ of length $D_*$, and $R_b(X, P, v) = \{v'\}$.
- By Theorem 2.1(a) (Paper #22 Theorem 3.4(a)), $v \in I_{\mathrm{iso}}(X)$ holds automatically, and $v'$ is the unique element of $T_P \setminus \{v\}$ at distance $3$ from $b$ in $K_P - vb$.
- Applying fixed-vertex `(SPS-4)` to $(X, P)$ with a permutation $\sigma \in S_4$ placing $x_i$ at slot $0$ produces $(X_\sigma, P_\sigma) \in \mathscr{M}$ with the **exact same** complement $K_P$, residual set $T_P$, minimizing witness $(u, v, b)$ (now with $u \in B_0(P_\sigma) = B_i(P)$ and $v \in I_{\mathrm{iso}}(X_\sigma)$), and complementary mobile union $\bigcup_{j \ne i} B_j(P)$. Theorem 2.1(c) eq. `(V.2)` applied to $(X_\sigma, P_\sigma)$ therefore yields the purely $K_P$-metric wall $\operatorname{dist}_{K_P - vb}(b, p) \ge \operatorname{dist}_{K_P}(b, p) \ge D_* + 1 \ge 4 > 3$ for **every** $p \in \bigcup_{j \ne i} B_j(P)$.
- Returning to the **original** bridge $P$ and its fixed-$B_i$ $3$-block `(RB)` fiber of $g_{K_P}$, we consequently have $\{w \in W' \setminus \{v\} : \operatorname{dist}_{K_P - vb}(b, w) = 3\} = \{v'\}$. Hence, for every supported state $Y$ of the original fixed-$B_i$ fiber with $v \in T'$, $(Y, P, u, v)$ remains a minimizing witness for $D_*$ with first edge $vb$, so Theorem 2.1(a) forces $\varnothing \ne R_b(Y, P, v) \subseteq T' \setminus \{v\} \subseteq W' \setminus \{v\}$, forcing $v' \in T'$!

Thus the fixed-$B_i$ $3$-block `(RB)` fiber of $g_{K_P}$ belongs to $\mathcal{M}_3(k, t; \vec{E})$ where $\vec{E} = \{(v_r \to v'_r)\}$ has target set $R(\vec{E}) = \mathcal{R}(X, P, i)$. Since $f(X) \ne 0$, this fiber is nonzero, so Theorem 3.2 immediately locks $\mathcal{R}(X, P, i) \subseteq T'$ and forces $|\mathcal{R}(X, P, i)| \le t - k = q - \delta - 1$. $\square$

---

## 4. Independent Exact Computational Verifications (`exp48` and `exp49`)

Although every proof in §3 is completely computer-free, we executed both exact finite verification suites requested in Design Note (Round 6) Priority 2 — passing with **zero discrepancies**:

### 4.1. `exp48_tight_signed_core_closure.py` (Exact $\mathbb{Q}$ verification, 16s total)

1. **The $945$-matching $(\delta, q) = (3, 4)$ ($k = t = 2$) non-$\operatorname{Sym}(V)$-invariant system:**
   - $945$ perfect matchings of $K_{10}$, $3{,}150$ `(RB)` $3$-term equations: exact $\mathbb{Q}$ rank = **$903$**, exact $\mathbb{Q}$ nullity = **$42 = C_5 = \dim S^{(5, 5)}$** (11.55s); all $42$ exact $\mathbb{Q}$ basis vectors verified against all $3{,}150$ equations.
   - Designating $M_0 = \{\{0, 1\}, \{2, 3\}, \{4, 5\}, \{6, 7\}, \{8, 9\}\}$ ($B_0 = \{0, 1\}$, $B_1 = \{2, 3\}$, $T = \{8, 9\}$, $v = 8, v' = 9$):

| Test | Off-Fiber `(V.2)` Restriction | Forbidden Matchings | Exact $\mathbb{Q}$ Dim | $M_0$ Zero? | Forced-Zero Columns |
|---|---|---:|---:|---|---:|
| **48A** | Fixed $B_0 = \{0, 1\}$, mobile $B_1 = \{2, 3\}$, $v = 8$: forbid $\{0, 1\} \in M$ & ($\{8, 2\}$ or $\{8, 3\} \in M$) | $30 / 945$ | **$32$** | **Yes** (all $3$ w/ $\{0,1\},\{2,3\},\{8,9\}$) | $45 / 945$ |
| **48B** | Unfrozen $B_0$ ($u = 0 \notin \{8, p\}$ automatic), mobile $B_1 = \{2, 3\}$: forbid $\{8, 2\}$ or $\{8, 3\} \in M$ | $210 / 945$ | **$14 = C_4$** | **Yes** | $315 / 945$ |
| **48C1** | Fixed $B_0 = \{0, 1\}$, **all three** mobile blocks $\{2..7\}$, $v = 8$ | $90 / 945$ | **$28$** ($42 - 14$) | **Yes** (all $105$ w/ $\{0,1\}$!) | $105 / 945$ |
| **48C2** | Unfrozen $B_0$, **all three** mobile blocks $\{2..7\}$, $v = 8$ (single minimizing contact, zero role symmetry!) | $630 / 945$ | **$0$** | **Yes** | **$945 / 945$** |
| **48D1** | Role-symmetrized 48A on $M_0$'s $5$ blocks | $400 / 945$ | **$6$** ($M_0$-disjoint only) | **Yes** (all $401$ touching $M_0$) | $401 / 945$ |
| **48D2** | Role-symmetrized 48A on two edge-disjoint matchings $M_0, M_1$ | $650 / 945$ | **$0$** | **Yes** | **$945 / 945$** |

   *(Notable discovery from Test 48C2: a **single** minimizing contact using `(V.2)` across all three mobile blocks $B_1 \cup B_2 \cup B_3 = \{2..7\}$ with unfrozen $B_0$ — valid because $u = 0 \notin \{8, p\}$ automatically — collapses the entire $42$-dimensional space to **`0`** without needing any role symmetry!)*

2. **Tight single-block systems $k = t \in \{1, 2, 3, 4, 5\}$ ($(\delta, q) = (2, 3), \dots, (6, 7)$, exact $\mathbb{Q}$):**
   - Exact Catalan nullities $C_k = 1, 2, 5, 14, 42$, exact complement duality $h(S \setminus B) = (-1)^k h(B)$ verified on every basis vector;
   - Weak earlier §V.3 restriction (forbidding ONLY the $k$ subsets $(T \setminus \{v\}) \cup \{p\}, p \in B_1$): surviving dims `0, 0, 2, 10, 37`, and original coordinate **$h(B_1) = 0$ identically** for all $k = 1..5$;
   - Strong `(V.3)` implication ($v \notin B \implies v' \notin B$, $k \ge 2$): forbids `2, 6, 20, 70` subsets and collapses the **entire $C_k$-space to `0`** for all $k = 2, 3, 4, 5$.

3. **Full ordered-partition $2$-block tight `(RB)` systems (NO block symmetry assumed, exact $\mathbb{Q}$):**
   - $k = t = 1$ ($N = 3$, $6$ states, $6$ eqs): rank $5$, dim **$1$**, $S_3$-alternation forced automatically;
   - $k = t = 2$ ($N = 6$, $90$ states, $120$ eqs): rank $85$, dim **$5 = C_3$**, $S_3$-symmetry forced automatically; single residual implication ($24$ forb) $\implies$ dim **`0`**;
   - $k = t = 3$ ($N = 9$, $1{,}680$ states, $2{,}520$ eqs): rank $1{,}638$, dim **$42 = \dim S^{(3,3,3)}$**, $S_3$-alternation forced automatically; single residual implication ($420$ forb) $\implies$ dim **`0`**.

### 4.2. `exp49_support_implication_modules.py` (749 single-block + 48 multi-block + 3 negative-control checks, 0 discrepancies)

1. **Single-block support-implication modules across ALL 28 pairs $(k, t)$ ($2 \le k \le 5$, $k \le t \le k + 6$, up to $\binom{16}{5} = 4{,}368$ subsets):**
   - Tested **749** directed-graph instances (covering empty, single edge, $2$-disjoint, $3$-disjoint, $4$-disjoint, out-stars $K_{1,2..4}$, in-stars, directed paths $P_{3..5}$, directed cycles $C_{2..4}$, transitive $T_3$, $K_{2,2}$, $2 \times C_2$, $C_2$ + tails, plus sharp threshold sweeps at $r^* - 1$ and $r^* = t - k + 1$): **656** verified over exact $\mathbb{Q}$ (including explicit verification that EVERY basis vector has zero support on every $B$ intersecting $R(\vec{E})$) and **93** verified over two independent large primes $\mathbb{F}_{10^9 + 7}$ & $\mathbb{F}_{10^9 + 9}$ (`0` discrepancies with eq. `(7)`!).
   - Sample exact dimensions $\dim \mathcal{M}(k + t, k; \vec{E})$ as a function of target count $r = |R(\vec{E})|$:
     - $k = 2, t = 2..8$: $r = 0 \to (2, 5, 9, 14, 20, 27, 35)$; vanishing threshold $r^* = t - 1 \in \{1, \dots, 7\}$ (with $\dim(r^* - 1) = 2 \to \dim(r^*) = 0$);
     - $k = 3, t = 3..9$: $r = 0 \to (5, 14, 28, 48, 75, 110, 154)$; vanishing threshold $r^* = t - 2 \in \{1, \dots, 7\}$ (with $\dim(r^* - 1) = 5 \to \dim(r^*) = 0$);
     - $k = 4, t = 4..10$: $r = 0 \to (14, 42, 90, 165, 275, 429, 637)$; vanishing threshold $r^* = t - 3 \in \{1, \dots, 7\}$ (with $\dim(r^* - 1) = 14 \to \dim(r^*) = 0$);
     - $k = 5, t = 5..11$: $r = 0 \to (42, 132, 297, 572, 1001, 1638, 2548)$; vanishing threshold $r^* = t - 4 \in \{1, \dots, 7\}$ (with $\dim(r^* - 1) = 42 \to \dim(r^*) = 0$).

2. **Multi-block `(RB)` support-implication modules (exact $\mathbb{Q}$, $48$ checks):**
   - $m = 2, k = 1, t = 1..3$: $\dim \mathcal{K}_2(1, t) = (1, 5, 11)$; every digraph of target count $r$ matches $\dim \mathcal{K}_2(1, t - r)$ identically ($11 \to 5 \to 1 \to 0$) with $R(\vec{E}) \subseteq T$ locked on every basis vector;
   - $m = 2, k = 2, t = 2..4$: $\dim \mathcal{K}_2(2, t) = (5, 42, 140)$; every digraph of target count $r$ (disjoint, out-star, in-star, $P_3, C_2, T_3, C_3$) matches $\dim \mathcal{K}_2(2, t - r)$ identically ($140 \to 42 \to 5 \to 0$) with $R(\vec{E}) \subseteq T$ locked;
   - $m = 3, k = 1, t = 1..3$: $\dim \mathcal{K}_3(1, t) = (1, 14, 47)$; every digraph of target count $r$ matches $\dim \mathcal{K}_3(1, t - r)$ identically ($47 \to 14 \to 1 \to 0$) with $R(\vec{E}) \subseteq T$ locked.

3. **Negative control — Disjunctive implication ($|D_v| = 2$) at tight $t = k$ (exact $\mathbb{Q}$):**
   - Forbidding $(0 \notin B \text{ and } \{1, 2\} \subseteq B)$ leaves exact $\mathbb{Q}$ dimensions **$1, 2, 5$** ($= C_{k - 1} > 0$) at $k = t = 2, 3, 4$ (out of $C_k = 2, 5, 14$), certifying that Paper #22 Theorem 3.2's uniqueness $|R_b(X, P, v)| = 1$ (producing single-target implications rather than disjunctive ones) is genuinely indispensable.

---

## 5. Exact Remaining Scope Boundaries

1. **Box 1 ERC:** With Corollary 1.3(i), **all connected $\{r, r+1\}$-bidegreed high cores $C$** (and all $r$-regular cores) in Box 1 — $L(G) = \varnothing$ (or $\delta(C) \ge d + 2$; equivalent for surviving rival pairs by `ZERO_FLOOR_AND_D1_MULTIGRAPH_ERC.md` Cor. 1b), $r := \delta(C)$ — are now unconditionally edge-reconstructible. The **sole** remaining Box 1 ERC cases are:
   - **non-bidegreed** high cores $C$ (containing vertices of core degree $\ge \delta_C + 2$) evading Conditions 1–7 of `GENERAL_HIGH_CORE_ERC.md`, and
   - **disconnected** $\{r, r+1\}$-bidegreed high cores $C$ (e.g. components with $\rho(C) = \infty$ or multi-component degree mixing).
2. **Abstract multi-orbit real signed kernels `(SK3-CONST)` (not arising from a single-class core or two-orbit ERC pair):**
   - Closed unconditionally for all $q = \delta + 1$ ($t = k$, Theorem 2.2) and all odd $\rho \ge 5$ (`TWO_PATH_EXCHANGE_ERC.md` Thm 1.1).
   - At $q \ge \delta + 2$ ($t > k$), Corollary 3.3 bounds $|\mathcal{R}(X, P, i)| \le q - \delta - 1$ and locks every forced replacement target permanently in $T'$ on the fixed-$B_i$ $3$-block `(RB)` fiber; closing arbitrary multi-orbit `(SK3-CONST)` kernels at $t > k$ remains open unless either $q - \delta$ distinct targets are produced at one block or a non-isomorphism substitute for Endpoint Balance is found.
