# Hostile Audit and Repair of the Common-FDS Feature-Determinant Falsifier, Single-Step-Run Rigidity, and Two-Orbit Common-FDS Obstructions in $d = 1$ Pure Box 2A ERC

Research note · 18 December 2026 · Complete self-contained resolution of Design Note (Round 6) Priority 4 (`Design Note (Round 6)` §VI, §VIII.2, §IX Priority 4), built directly on the independently refereed (`SOUND`) papers `OVERLAPPING_FACE_ANNIHILATION_ERC.md` (Paper #9), `TWO_ORBIT_CORE_RIGIDITY_ERC.md` (Paper #20), and `AFFINE_SLICE_PURE_BOX2A_ERC.md` (Paper #21).

**All main results (Lemma 1 and Theorems 1–3) are 100% computer-free.** Exact independent symbolic, rational, linear-algebraic, and full-graph combinatorial verification is provided by the companion zero-dependency Python scripts `exp52_feature_determinant_audit.py` and `exp53_symmetrization_certificate.py`.

> **Referee Audit Note (17 December 2026):** Independently refereed **`SOUND AFTER STATED FIXES`**. Specifically: (1) the determinant witness in Theorem 1 establishes nonvanishing, $S_N$-invariance, uniform floor $r$, `(SYS)` satisfaction, and a common joint $(x, y)$-bidegree multiset (`N = 6,328` at $r=2$ and `N = 17,204` at $r=3$), without claiming an independent orbit-count lower bound beyond nonvanishing; (2) Theorem 2's single-step-run vanishing applies strictly to a single consecutive pair of occupied full-degree levels (not arbitrarily many disjoint separated two-level runs).

---

## 1. Setup, Global Incidence System, Audit Log, and Main Theorems

Fix a finite site set $Z_0$ of size $N := |Z_0| \ge 2$, and set $d = 1$. Consider polynomials $F(x, y) \in \mathbb{R}[x_i : i \in Z_0,\; y_{\{u, v\}} : \{u, v\} \in \binom{Z_0}{2}]$ (with **undirected** loopless multigraph edge variables $y_{uv} = y_{vu}$, $u \ne v$), written in monomial form $F(x, y) = \sum_{(\alpha, \beta)} c(\alpha, \beta)\, x^\alpha y^\beta$, where $\alpha \in \mathbb{Z}_{\ge 0}^{Z_0}$ is the load vector and $\beta$ is a loopless multigraph on $Z_0$ with edge multiplicities $m_\beta(uv) := m_\beta(\{u, v\}) \ge 0$ and core degrees $d_\beta(h) := \sum_{u \ne h} m_\beta(hu)$.

In the exact normalization of Papers #20–#21 (which matches earlier §VI verbatim), define the differential operators
$$
D_\varnothing := \sum_{i \in Z_0} \partial_{x_i}, \qquad
\mathcal{U} := \sum_{\{u, v\} \in \binom{Z_0}{2}} (x_u + x_v) \partial_{y_{uv}} = \sum_{i \in Z_0} x_i \mathcal{D}_i, \qquad
\mathcal{D}_i := \sum_{j \in Z_0 \setminus \{i\}} \partial_{y_{ij}}, \qquad
\mathcal{H}_\varnothing := \sum_{\{u, v\} \in \binom{Z_0}{2}} \partial_{y_{uv}} = \frac{1}{2}[D_\varnothing, \mathcal{U}].
$$
For a bihomogeneous polynomial $F(x, y)$ of bidegree $(q, p)$ ($q = \sum_i \alpha_i$, $p = \sum_{u < v} m_\beta(uv)$) and site floors $\mathbf{r} = (r_h)_{h \in Z_0} \in \mathbb{Z}_{\ge 0}^{Z_0}$, the $d = 1$ **global pure Box 2A incidence system** (Paper #21 eqs. (25), (26), (33)) is
$$
\mathcal{U} F = 0, \qquad D_\varnothing F = 0, \qquad F \in \bigcap_{h \in Z_0} \big(y_{hu} : u \in Z_0 \setminus \{h\}\big)^{r_h}. \tag{SYS}
$$
When $r_h = r$ for all $h \in Z_0$, we say $F$ has **uniform core floor $r$**. We say $F$ has:
- a **common full-degree multiset (common FDS)** $\mathbf{D}$ if $\operatorname{sort}\big(\alpha_h + d_\beta(h) : h \in Z_0\big) = \mathbf{D}$ for every $(\alpha, \beta) \in \operatorname{supp}(F)$;
- a **common joint $(x, y)$-bidegree multiset** $\mathbf{B}$ if the multiset $\{\!\{(\alpha_h, d_\beta(h)) : h \in Z_0\}\!\} = \mathbf{B}$ is identical for every $(\alpha, \beta) \in \operatorname{supp}(F)$ (which simultaneously forces a common FDS, a common core-degree multiset, and a common load multiset).

For any multiset $\mathbf{D}$ of nonnegative integers and any $D \in \mathbf{D}$, define its **downward contiguous run length**
$$
\ell_{\mathbf{D}}(D) := \max\big\{t \ge 0 : D, D - 1, \dots, D - t \in \mathbf{D}\big\} \ge 0.
$$

---

### Lemma 1 (Automatic Implication Chain `(SYS)` $\Longrightarrow$ `(H2) + (MU) + (OFA) + (TD)`)
Every bihomogeneous polynomial $F(x, y) \in \mathbb{R}[x, y]$ of bidegree $(q, p)$ satisfying (SYS) with floors $(r_h)_{h \in Z_0}$ automatically satisfies:
1. **`(H2)`:** $\mathcal{H}_\varnothing F = 0$;
2. **`(MU)`:** $\mathcal{D}_{i_1} \cdots \mathcal{D}_{i_{q+1}} F = 0$ for all $i_1, \dots, i_{q+1} \in Z_0$;
3. **`(OFA)`:** $\mathcal{D}_h^s F = 0$ for every $h \in Z_0$ and every integer $s \ge 1$ with $s > q - r_h$;
4. **`(TD)`:** the translated polynomial $\Psi(\mathbf{s}; x, y) := F\big(x,\, (y_{uv} + s_u + s_v)_{u < v}\big)$ satisfies $\deg_{\mathbf{s}}(\Psi) \le q$ and $\deg_{s_h}(\Psi) \le q - r_h$ for every $h \in Z_0$ with $r_h \le q$.

Moreover, in $d = 1$ pure bipartite Box 2A (Paper #21 Theorem 1), the core $\mathcal{B}(\beta)$ is a **loopless multigraph** (parallel $y_{uv}$-edges are explicitly permitted), so any nonzero $S_N$-invariant solution of (SYS) with uniform floor $r \ge 3$ is an authentic algebraic falsifier of the full global linear operator system of Papers #9, #20, and #21.

---

### Hostile Audit Log of earlier §VI (`Design Note (Round 6)` §VI.1–§VI.4)

A line-by-line hostile audit of earlier §VI confirms that **the determinant mechanism (§VI.1) and the polynomial $P = \prod_i P_i$ (§VI.2) are algebraically sound**, and that the symmetrization $F = \sum_{\sigma \in S_N} \sigma P$ is **indeed nonzero** — **but earlier noncancellation proof in §VI.3 contains two genuine mathematical errors, and §VIII.2 overlooks a critical negative-control property of its own construction:**

> **Catch #1 (Boundary error at offset $s = 2$ in §VI.3, lines 1373–1400).**
> earlier specifies that the $k + 1$ rows with $a = 0$ be chosen *"nonconsecutive in $2, \dots, n+1$"* and *"do not include $n+1$"*, claiming *"at each interior offset, two consecutive recipient rows occur"*. **This is false at offset $s = 2$:** from incoming sources $\{i - 1, i - j, i - j - 1\}$ with $j \in \{2, \dots, n + 1\}$, group $i + 2$ receives an edge from group $i$ **only** at row $j = 2$ (since $j = 1 \notin \{2, \dots, n + 1\}$). Under earlier stated bullets, assigning $a = 0$ to $j = 2$ (e.g. $\{2, 4, \dots, 2k+2\}$) is permitted and leaves **zero** edges between anchor-tagged rows on all $g$ arcs $i \to i + 2$. *(Furthermore, at $r = 3$, $j = 2$ is the unique palindromic incoming code $\{i-1, i-2, i-3\}$ invariant under cyclic reversal!)* To witness every tournament arc with tagged-to-tagged edges, **both** endpoints $j = 2$ and $j = n + 1$ must be excluded from the $a = 0$ set.
>
> **Catch #2 (Structural flaw in Step 3 of §VI.3, lines 1430–1440 — undirected edges vs. directed tournament).**
> earlier asserts that *"once the anchors are identified"*, the edges between tagged blocks recover the directed cyclic tournament on $\mathbb{Z}/g\mathbb{Z}$, forcing the anchor permutation $\tau$ to be a cyclic translation. **This is circular as written:** the polynomial variables $y_{uv} = y_{vu}$ are **undirected**. Knowing that every pair of distinct tagged blocks $T_a, T_b$ has at least one edge between them yields only the **complete undirected graph $K_g$** (automorphism group $S_g$, not $\mathbb{Z}/g\mathbb{Z}$). Even recording the exact undirected edge multiplicities $w(T_a, T_b)$ recovers only the **undirected $g$-cycle $C_g$** (from the heavy $s = 1$ bundle weight $(r - 2)(n - k - 1) \gg 2$), whose automorphism group is the **dihedral group $D_g$ of order $2g$** — explicitly admitting the orientation-reversing dihedral flips $\tau(i) = c - i \pmod g$!
> **Repair:** We replace Step 3 with a shorter, 100% elementary two-step proof:
> - **Step 3a:** Heavy $s = 1$ block multiplicities recover $C_g$ ($\tau \in D_g$) with **zero** need for tournament-arc witnessing;
> - **Step 3b:** Dihedral reversals $\tau(i) = c - i$ are eliminated by **two independent arguments**: (i) a **one-line universal max-outdegree argument** (giving feature $(k, 0)$ at $j = 2$ one anchor edge and $k - 1 = 3r + 2$ edges to $T_{i+1}$, which under reversal become $3r + 2 > r$ incoming edges in $M'$, impossible); and (ii) for earlier exact $r \ge 3$ family, **chirality of every untagged row with $j \ge 3$** (requiring no non-anchor allocation constraint at all!).
>
> **Catch #3 (Negative-control strengthening vs. earlier §VIII.2 line 1721).**
> earlier §VIII.2 proposes *"common core-degree multisets, not just common full-degree multisets"* as a candidate positive fix. In fact, in **every** monomial of earlier own falsifier $F$ (and our $r \ge 2$ sharpening), every row $(i, j)$ has $(x\text{-deg}, y\text{-deg}) = (b_u, r + a_u)$ as $(a_u, b_u)$ bijects onto $\mathcal{A}_k$, and every anchor $h_i$ has $(0, n)$. Thus $F$ **already possesses a common joint $(x, y)$-bidegree multiset** — simultaneously a common full-degree multiset, a **common core-degree multiset**, and a **common load multiset**! Common core-degree multiset alone therefore **cannot** force vanishing without an additional structural hypothesis (such as bounded occupied levels or small orbit count).

---

### Theorem 1 (Repaired and Sharpened $S_N$-Invariant Common-Joint-Bidegree Falsifiers — All $r \ge 2$)
1. **(Sharpened 2-Source Family — All $r \ge 2$):** For every integer $r \ge 2$, set
   $$
   k := 3(r + 1), \qquad n := \binom{k + 2}{2}, \qquad g := 2(n + 1) + 1 = 2n + 3, \qquad N := g(n + 1), \qquad p = q := g n(r + 1),
   $$
   and assign each row site $(i, j) \in (\mathbb{Z}/g\mathbb{Z}) \times \{2, \dots, n + 1\}$ the incoming source-group multiset $\{(i - 1)^{r - 1},\, (i - j)^1\} \pmod g$ (and each private anchor $h_i$ multiplicity $n$ from group $i$). Then the Reynolds symmetrization $F := \sum_{\sigma \in S_N} \sigma P$ of $P := \prod_{i \in \mathbb{Z}/g\mathbb{Z}} P_i$ is a **nonzero, $S_N$-invariant**, bihomogeneous polynomial of bidegree $(q, p)$ satisfying **(SYS)** with uniform core floor $r$ (hence all of `(H2)`, `(MU)`, `(OFA)`, `(TD)`), and supported on the **single common joint $(x, y)$-bidegree multiset**
   $$
   \mathbf{B}_{r, g} := \bigsqcup_{i \in \mathbb{Z}/g\mathbb{Z}} \Big(\big\{(b,\; r + a) : (a, b) \in \mathcal{A}_k\big\} \sqcup \big\{(0, n)\big\}\Big). \tag{B}
   $$
   Its smallest instance ($r = 2$) has
   $$
   k = 9, \quad n = 55, \quad g = 113, \quad N = 6{,}328, \quad p = q = 18{,}645.
   $$
2. **(Repaired earlier 3-Source Family — All $r \ge 3$):** For every integer $r \ge 3$, with $k = 3(r + 1)$, $n = \binom{k + 2}{2}$, $g = 2(n + 2) + 1 = 2n + 5$, $N = g(n + 1)$, $p = q = gn(r + 1)$, and earlier exact incoming source-group multiset $\{(i - 1)^{r - 2},\, (i - j)^1,\, (i - j - 1)^1\} \pmod g$, the symmetrization $F = \sum_{\sigma \in S_N} \sigma P$ is likewise **nonzero, $S_N$-invariant**, satisfies **(SYS)** with uniform floor $r$ (hence `(H2)`, `(MU)`, `(OFA)`, `(TD)`), and has the common joint $(x, y)$-bidegree multiset $\mathbf{B}_{r, g}$. Its smallest instance ($r = 3$, the first authentic $d = 1$ pure Box 2A floor) is earlier $$
   k = 12, \quad n = 91, \quad g = 187, \quad N = 17{,}204, \quad p = q = 68{,}068.
   $$
3. **(Exact Scope — What Theorem 1 Disproves and Preserves):** Theorem 1 disproves universal vanishing of $S_N$-invariant solutions of (SYS) even under the strongest degree-sequence hypothesis (**common joint $(x, y)$-bidegree multiset** + arbitrarily large uniform floor $r$). However, every falsifier in Theorem 1 violates two fundamental ERC structural regimes: (i) its full-degree multiset has a long contiguous run of $k + 1 = 3r + 4 \ge 10$ consecutive levels ($r, r+1, \dots, r+k$, plus isolated anchor level $n$), and (ii) its support explodes across astronomically many $S_N$-orbits and variable unrooted cores $\mathcal{B}(\beta)$.

---

### Theorem 2 (Level-Run Load Ceiling and Complete Single-Step-Run Common-FDS Rigidity)
Let $N \ge 2$, $d = 1$, and let $F(x, y) \in \mathbb{R}[x, y]$ be bihomogeneous of bidegree $(q, p)$ with $q \ge 1$, $p \ge 1$, supported on a common full-degree multiset $\mathbf{D}$. Decompose $F = \sum_{\Delta \in S_{Z_0} \cdot \mathbf{D}} F_\Delta(x, y)$ by labeled full-degree vector $\Delta$.
1. **(Level-Run Load Ceiling — $D_\varnothing F = 0$ alone, no $S_N$-invariance):** If $D_\varnothing F = 0$, then for every $\Delta \in S_{Z_0} \cdot \mathbf{D}$ and every site $u \in Z_0$,
   $$
   \partial_{x_u}^{\ell_{\mathbf{D}}(\Delta_u) + 1} F_\Delta = 0 \qquad \big(\text{equivalently } \alpha_u \le \ell_{\mathbf{D}}(\Delta_u) \;\text{ for every } (\alpha, \beta) \in \operatorname{supp}(F_\Delta)\big). \tag{LR}
   $$
   In particular, whenever $F \ne 0$, setting $k_{\max} := \max_{(\alpha, \beta) \in \operatorname{supp}(F),\, u \in Z_0} \alpha_u$ gives $k_{\max} \le \max_{D \in \mathbf{D}} \ell_{\mathbf{D}}(D) \le |\operatorname{set}(\mathbf{D})| - 1$ and $q \le \sum_{D \in \mathbf{D}} \ell_{\mathbf{D}}(D)$; hence if $\mathbf{D}$ contains no two consecutive integers (all $\ell_{\mathbf{D}}(D) = 0$), then **$F = 0$**. *(Bound (LR) is sharp at every single level of Theorem 1's falsifiers: $\ell(n) = 0 \implies \alpha_{h_i} = 0$, and $\ell(r + d) = d = \max_{a+b=d} b$ for $0 \le d \le k$.)*
2. **(Complete Vanishing of Every Positive Single-Step-Run FDS — NO $S_N$-invariance, NO connectedness, NO two-orbit restriction):** Suppose $D_\varnothing F = 0$ and $\mathcal{U} F = 0$, and suppose $\mathbf{D}$ contains **exactly one** consecutive pair $\{D_*, D_* + 1\} \subseteq \mathbf{D}$ with **$D_* \ge 1$**, while every other occupied level $M \in \mathbf{D} \setminus \{D_*, D_* + 1\}$ is **isolated** ($M - 1 \notin \mathbf{D}$ and $M + 1 \notin \mathbf{D}$). Then **$F = 0$**!
   In particular, **$F = 0$** unconditionally for:
   - **every 2-level common FDS** $\mathbf{D} = (D_1^{m_1}, D_2^{m_2})$ with $0 \le D_1 < D_2$, $m_1, m_2 \ge 1$, and either $D_1 \ge 1$ or $D_2 \ge D_1 + 2$;
   - **every anchor-augmented 2-level common FDS** $\mathbf{D} = (D_1^{m_1}, (D_1 + 1)^{m_2}, n^g)$ with $D_1 \ge 1$ and $n \ge D_1 + 3$ (proving that Theorem 1's anchor architecture is strictly impossible at feature degree $k = 1$ for any positive floor!).
3. **(Exact Sharpness at $D_* = 0$):** Suppose the unique consecutive pair in $\mathbf{D}$ is $\{0, 1\}$ (with all other levels $M \in \mathbf{D} \setminus \{0, 1\}$ isolated, hence $M \ge 3$).
   - Without $S_N$-invariance, nonzero solutions **exist**: at $N = 4, \mathbf{D} = (0^1, 1^3), q = p = 1$, the solution space of $D_\varnothing F = \mathcal{U} F = 0$ is $3$-dimensional, spanned by $L_h(x, y) := (x_j - x_k) y_{hi} + (x_k - x_i) y_{hj} + (x_i - x_j) y_{hk}$ ($h \in \{1, 2, 3, 4\}$, where $\{i < j < k\} = \{1, 2, 3, 4\} \setminus \{h\}$).
   - **With $S_N$-invariance** (even under $D_\varnothing F = 0$ alone!), **$F = 0$** unconditionally for every $q \ge 1, p \ge 1$.

---

### Theorem 3 (Two-Orbit Common-FDS Rigidity and Universal $r \ge 1$ Core-Bridge Obstructions)
Let $N \ge 2$, $d = 1$, and let $F(x, y) \ne 0$ be an **$S_N$-invariant**, bihomogeneous polynomial of bidegree $(q, p)$ ($q \ge 1, p \ge 1$), supported on **at most two $S_N$-orbits** of labeled pairs $(\alpha, \beta)$ and sharing a **common full-degree multiset** $\mathbf{D}$. *(No ERC graph, edge-deck, fixed-core, or $r \ge 3$ assumption is made.)*

1. **(Intrinsic Single-Core & Orbit-Load Rigidity — $D_\varnothing F = 0$ alone):**
   - $F$ is supported on **exactly** two distinct $S_N$-orbits $\mathcal{O}_1 \ne \mathcal{O}_2$, so $F(x, y) = c_1 \sum_{(\alpha, \beta) \in \mathcal{O}_1} x^\alpha y^\beta + c_2 \sum_{(\alpha, \beta) \in \mathcal{O}_2} x^\alpha y^\beta$ with opposite-sign constants **$c_1 c_2 < 0$**.
   - $\mathcal{O}_1$ and $\mathcal{O}_2$ share a **single unrooted loopless multigraph core** $\beta_1 \cong \beta_2 =: \mathcal{B}$, with uniform floor $r := \min_{h \in Z_0} d_{\mathcal{B}}(h) \ge 0$ and balance identity
     $$
     c_1 |\operatorname{Aut}(\mathcal{B}) \cdot \alpha_1| + c_2 |\operatorname{Aut}(\mathcal{B}) \cdot \alpha_2| = 0. \tag{BAL}
     $$
   - Whenever **$q \ge 2$**, for every $\operatorname{Aut}(\mathcal{B})$-orbit $\mathcal{O} \subseteq Z_0$:
     - $\alpha_1$ and $\alpha_2$ have the **exact same orbit-load histogram** $h_{\mathcal{O}}(\alpha_1) = h_{\mathcal{O}}(\alpha_2)$ with **contiguous support** $\{0, 1, \dots, k_{\max}(\mathcal{O})\}$ (forcing $|\mathcal{O}| \ge k_{\max}(\mathcal{O}) + 1$ whenever $k_{\max}(\mathcal{O}) \ge 1$);
     - **(Twin-Orbit Exclusion)** no active $\operatorname{Aut}(\mathcal{B})$-orbit $\mathcal{O}$ ($k_{\max}(\mathcal{O}) \ge 1$) can be a **twin class** of $\mathcal{B}$ (a class in which every unordered pair $\{u, v\} \subseteq \mathcal{O}$ is transposed by some $\tau \in \operatorname{Aut}(\mathcal{B})$ fixing $Z_0 \setminus \{u, v\}$). In particular, every isolated vertex ($d_{\mathcal{B}}(u) = 0$) satisfies $\alpha_u = 0$.
   *(Sharpness of $q \ge 2$ under $D_\varnothing F = 0$ alone: at $q = 1$, any core $\mathcal{B}$ with two distinct same-degree orbits $\mathcal{O}_A, \mathcal{O}_B$ supports $F^\beta(x) = |\mathcal{O}_B| \sum_{u \in \mathcal{O}_A} x_u - |\mathcal{O}_A| \sum_{v \in \mathcal{O}_B} x_v$, which satisfies $D_\varnothing F = 0$ and common FDS with $q_{\mathcal{O}_A}(\alpha_1) = 1 \ne 0 = q_{\mathcal{O}_A}(\alpha_2)$.)*

2. **(Universal Core-Bridge Obstructions and Dominated Bidegreed Closure — adding $\mathcal{U} F = 0$, ALL $r \ge 1$):**
   Assume $D_\varnothing F = \mathcal{U} F = 0$ and $r := \min_{h \in Z_0} d_{\mathcal{B}}(h) \ge 1$. Put $k_{\max} := \max_{h \in Z_0} (\alpha_1)_h \ge 1$, $Z_{\min} := \{h : d_{\mathcal{B}}(h) = r\}$, and $L_{\mathcal{B}} := \{h : d_{\mathcal{B}}(h) = r + 1\}$. Then:
   - **(a) Automatic $q$-floor, non-regularity, and $Z_{\min}$-independence:** $\mathcal{B}$ is non-regular ($Z_{\min} \subsetneq Z_0$), $Z_{\min}$ is an independent set of $\mathcal{B}$, and
     $$
     q \ge r + \max_{h \in Z_0} \sum_{i \in Z_{\min} \setminus \{h\}} m_{\mathcal{B}}(ih) \ge r + 1 \ge 2 \tag{MIW}
     $$
     (so Part 1's $q \ge 2$ conclusions hold **automatically**!).
   - **(b) Max-Load Isolation:** no site $i \in Z_0$ attaining $(\alpha_1)_i = k_{\max}$ is adjacent in $\mathcal{B}$ to any vertex of $Z_{\min}$.
   - **(c) Universal Multigraph Shortest-Bridge Rotation (all $r \ge 1$):** if $\mathcal{B}$ contains any $(r, r + 1)$-bridge path (a walk between distinct vertices of $Z_{\min}$ with interior vertices in $L_{\mathcal{B}}$), let $\rho := \rho(\mathcal{B}) \ge 2$ be its global minimum length. Then:
     1. **$c_2 = -c_1$** (hence $|\mathcal{O}_1| = |\mathcal{O}_2|$ and $|\operatorname{Aut}(\mathcal{B}) \cdot \alpha_1| = |\operatorname{Aut}(\mathcal{B}) \cdot \alpha_2|$);
     2. **$\rho \ge 3$ is odd**, and every edge on every shortest $(r, r + 1)$-bridge path $\gamma = (u_0, u_1, \dots, u_\rho)$ is **simple** ($m_{\mathcal{B}}(u_t u_{t+1}) = 1$);
     3. **every vertex $u_t$ ($0 \le t \le \rho$) on $\gamma$ satisfies $(\alpha_1)_{u_t} \le k_{\max} - 1$**.
   - **(d) Orbit Wall & Unconditional Closure of Dominated $\{r, r + 1\}$-Bidegreed Cores (all $r \ge 1$, all $q \ge 1$):**
     - If every vertex of $Z_{\min}$ lies on a shortest $(r, r + 1)$-bridge path of $\mathcal{B}$, then $\mathcal{B}$ contains a **non-twin** $\operatorname{Aut}(\mathcal{B})$-orbit $\mathcal{O}^*$ of size $|\mathcal{O}^*| \ge k_{\max} + 1 \ge 2$ at distance $\ge 2$ from $Z_{\min}$ (disjoint from $Z_{\min} \cup N_{\mathcal{B}}(Z_{\min})$).
     - Consequently, **no** two-orbit $S_N$-invariant Common-FDS solution $F \ne 0$ of $D_\varnothing F = \mathcal{U} F = 0$ can have a connected $\{r, r + 1\}$-bidegreed core $\mathcal{B}$ satisfying $L_{\mathcal{B}} \subseteq N_{\mathcal{B}}(Z_{\min})$, for **any** $r \ge 1$ and **any** $q \ge 1$ (extending Paper #20 Theorem 3 Part 3 from pure bipartite Box 2A at $r \ge 3$ to abstract two-orbit incidence kernels at all $r \ge 1$).

---

## 2. Complete Computer-Free Proofs

### Step 0. Proof of Lemma 1 (`(SYS)` $\Longrightarrow$ `(H2)+(MU)+(OFA)+(TD)`)

1. **`(H2)`:** Since $[D_\varnothing, \mathcal{U}] = \sum_i \sum_{u < v} [\partial_{x_i}, x_u + x_v] \partial_{y_{uv}} = 2 \sum_{u < v} \partial_{y_{uv}} = 2 \mathcal{H}_\varnothing$, the equations $D_\varnothing F = 0$ and $\mathcal{U} F = 0$ immediately yield $\mathcal{H}_\varnothing F = \frac{1}{2}(D_\varnothing \mathcal{U} - \mathcal{U} D_\varnothing) F = 0$.
2. **`(MU)`:** Treat $F(x) \in V[x_1, \dots, x_N]_q$ as a homogeneous degree-$q$ polynomial in $x$ with coefficients in $V := \mathbb{R}[y]$, on which the operators $\mathcal{D}_1, \dots, \mathcal{D}_N$ pairwise commute. Fix any vectors $x, u \in \mathbb{R}^N$, write $A := \sum_i x_i \mathcal{D}_i$ and $B := \sum_i u_i \mathcal{D}_i$ (so $AB = BA$), and expand the univariate polynomial $F(x + s u) = \sum_{j = 0}^q s^j G_j \in V[s]$ (with $G_0 = F(x)$). Because $\mathcal{U} F = 0$ holds identically in $x$, substituting $x \mapsto x + s u$ gives $(A + s B) \sum_{j = 0}^q s^j G_j = 0$ identically in $s$. Comparing powers of $s$ yields:
   $$
   A G_0 = 0, \qquad A G_j + B G_{j - 1} = 0 \;\; (1 \le j \le q), \qquad B G_q = 0.
   $$
   Chasing powers of $B$ via $B G_{j - 1} = -A G_j$ (using $AB = BA$) gives
   $$
   B^{q + 1} G_0 = -A B^q G_1 = A^2 B^{q - 1} G_2 = \cdots = (-1)^q A^q (B G_q) = 0.
   $$
   Thus $(\sum_{i \in Z_0} u_i \mathcal{D}_i)^{q + 1} F(x, y) = 0$ for every $u \in \mathbb{R}^N$; polarizing in $u$ yields $\mathcal{D}_{i_1} \cdots \mathcal{D}_{i_{q + 1}} F = 0$ for all $i_1, \dots, i_{q + 1} \in Z_0$.
3. **`(OFA)` and `(TD)`:** Follow verbatim from `(MU)`, `(H2)`, and the site floors $r_h$ by `OVERLAPPING_FACE_ANNIHILATION_ERC.md` Theorems 2 (which applies to every integer $s \ge 1$ with $s > q - r_h$) and 4 *(and if $r_h > q$, Paper #9 Lemma 1 Part 2 at order $q + 1 \le r_h$ already forces $F = 0$)*. $\square$

---

### Step 1. Proof of Theorem 1 (Feature Determinants and Repaired Symmetrization)

#### Step 1.1. The single-group feature determinant $P_R(z)$
Fix $k \ge 1$ and $\mathcal{A}_k := \{(a, b) \in \mathbb{Z}_{\ge 0}^2 : a + b \le k\}$, ordered lexicographically by increasing $a$ and then increasing $b$. Then
$$
n := |\mathcal{A}_k| = \sum_{\ell = 0}^k (\ell + 1) = \binom{k + 2}{2}, \qquad
p_0 := \sum_{(a, b) \in \mathcal{A}_k} a = \sum_{a = 0}^k a(k + 1 - a) = \binom{k + 2}{3} = \frac{n k}{3} = \sum_{(a, b) \in \mathcal{A}_k} b =: q_0.
$$
Given disjoint site sets $R$ ($|R| = n$, with a fixed row order) and $C$, introduce formal variables $(z_w)_{w \in C}$, set $Y_u(z) := \sum_{w \in C} z_w y_{uw}$ for $u \in R$ (all edges loopless since $R \cap C = \varnothing$), and define the $n \times n$ determinant
$$
P_R(z) := \det \big[ M_R(x, y, z) \big], \qquad M_R(x, y, z)_{u,\; (a, b)} := x_u^b Y_u(z)^a \qquad \big(u \in R,\; (a, b) \in \mathcal{A}_k\big).
$$
1. **Exact $D_\varnothing$-invariance:** Under the flow $x_i \mapsto x_i + s$ for all $i \in Z_0$, every column $(a, b)$ transforms as
   $$
   (x_u + s)^b Y_u(z)^a = x_u^b Y_u(z)^a + \sum_{b' = 0}^{b - 1} \binom{b}{b'} s^{b - b'} x_u^{b'} Y_u(z)^a.
   $$
   Because $(a, b')$ has $a + b' < a + b \le k$ and strictly precedes $(a, b)$ in the lexicographic $(a, b)$-order, and the coefficients $\binom{b}{b'} s^{b - b'}$ are independent of $u \in R$, we have $M_R(x + s \mathbf{1}, y, z) = M_R(x, y, z) \, T_D(s)$ where $T_D(s)$ is upper-unitriangular ($\det T_D(s) = 1$). Hence $P_R(z)|_{x \mapsto x + s\mathbf{1}} = P_R(z)$ identically in $s$, so differentiating at $s = 0$ gives $D_\varnothing P_R(z) = 0$.
2. **Exact $\mathcal{U}$-invariance:** Under the flow $y_{uv} \mapsto y_{uv} + t(x_u + x_v)$ (with $x$ fixed), because $R \cap C = \varnothing$,
   $$
   Y_u(z) \longmapsto Y_u(z) + t \big(\alpha(z) x_u + \beta(z, x_C)\big), \qquad
   \alpha(z) := \sum_{w \in C} z_w, \qquad \beta(z, x_C) := \sum_{w \in C} z_w x_w,
   $$
   where **both** $\alpha(z)$ and $\beta(z, x_C)$ are completely independent of the row $u \in R$. Expanding by the trinomial theorem,
   $$
   x_u^b \big(Y_u(z) + t \alpha x_u + t \beta\big)^a = x_u^b Y_u(z)^a + \sum_{\substack{a' + c + d = a \\ a' < a}} \frac{a!}{a'!\, c!\, d!} t^{c + d} \alpha^c \beta^d \, x_u^{b + c} Y_u(z)^{a'}.
   $$
   For every term with $a' < a$, we have $a' + (b + c) = a + b - d \le a + b \le k$, so $(a', b + c) \in \mathcal{A}_k$ strictly precedes $(a, b)$ in the lexicographic $(a, b)$-order! Again $M_R(x, y + t Ax, z) = M_R(x, y, z) \, T_{\mathcal{U}}(t; \alpha, \beta)$ with $T_{\mathcal{U}}$ upper-unitriangular ($\det T_{\mathcal{U}} = 1$). Hence $P_R(z)|_{y \mapsto y + t Ax} = P_R(z)$ identically in $t$, so differentiating at $t = 0$ gives $\mathcal{U} P_R(z) = 0$.
3. **Per-coefficient extraction:** Since $D_\varnothing$ and $\mathcal{U}$ act on $(x, y)$ without touching $z$, **every** individual coefficient $[z^\mu] P_R(z) \in \mathbb{Z}[x, y]$ (for any $\mu \in \mathbb{Z}_{\ge 0}^C$ with $\sum_{w \in C} \mu(w) = p_0$) satisfies $D_\varnothing([z^\mu] P_R) = 0$ and $\mathcal{U}([z^\mu] P_R) = 0$, and is bihomogeneous of bidegree $(q_0, p_0)$.

#### Step 1.2. Unified coupled-group product $P = \prod_{i \in \mathbb{Z}/g\mathbb{Z}} P_i$
Fix $r \ge 2$ (for the 2-source family, **Mode A**) or $r \ge 3$ (for earlier 3-source family, **Mode B**). Set $k := 3(r + 1)$ and $n := \binom{k + 2}{2}$, so $p_0 = q_0 = \frac{nk}{3} = n(r + 1)$. Define the maximum offset and odd group count:
$$
s_{\max} := \begin{cases} n + 1 & \text{(Mode A, } r \ge 2\text{)}, \\ n + 2 & \text{(Mode B, } r \ge 3\text{)}, \end{cases}
\qquad
g := 2 s_{\max} + 1, \qquad
\mu_{\mathrm{h}} := \begin{cases} r - 1 & \text{(Mode A)}, \\ r - 2 & \text{(Mode B)} \end{cases} \ge 1.
$$
Take $g$ pairwise disjoint row groups $R_i = \{(i, j) : j = 2, \dots, n + 1\}$ ($i \in \mathbb{Z}/g\mathbb{Z}$, each ordered by increasing $j = 2, \dots, n + 1$) and $g$ pairwise disjoint private anchors $\{h_i : i \in \mathbb{Z}/g\mathbb{Z}\}$, giving $N = g(n + 1)$ sites in total.

For each $i \in \mathbb{Z}/g\mathbb{Z}$, define the column multiplicity function $\mu_i$ supported on $C_i \subseteq Z_0 \setminus R_i$ by assigning:
- multiplicity $n$ to the private anchor $h_i$;
- multiplicity $\mu_{\mathrm{h}}$ to $(i + 1, j)$ for every $j \in \{2, \dots, n + 1\}$;
- multiplicity $1$ to $(i + j, j)$ for every $j \in \{2, \dots, n + 1\}$;
- (in Mode B only) multiplicity $1$ to $(i + j + 1, j)$ for every $j \in \{2, \dots, n + 1\}$.

Check the three exact invariants of $\mu_i$:
1. **Disjointness and antisymmetry:** Every nonanchor target of group $i$ lies in $R_{i + s}$ for $s \in S := \{1, 2, \dots, s_{\max}\}$. Because $g = 2 s_{\max} + 1$, $S \cap (-S) = \varnothing$ and $S \sqcup (-S) = (\mathbb{Z}/g\mathbb{Z}) \setminus \{0\}$. In particular, $C_i \cap R_i = \varnothing$, all prescribed targets in $C_i$ are pairwise distinct sites (note $(i + 1, j)$ has $s = 1$, $(i + j', j')$ has $s = j' \ge 2$, and $(i + j'' + 1, j'')$ has $s = j'' + 1 \ge 3$ with $(i + j', j') = (i + j'' + 1, j'')$ impossible modulo $g$), and **the edge sets $E_i := \{\{u, w\} : u \in R_i, w \in C_i\}$ ($i \in \mathbb{Z}/g\mathbb{Z}$) are pairwise disjoint**.
2. **Exact row-group outgoing and incoming totals:** For every $i \in \mathbb{Z}/g\mathbb{Z}$,
   $$
   \sum_{w \in C_i} \mu_i(w) = n + \mu_{\mathrm{h}} n + \begin{cases} n & \text{(Mode A)} \\ 2n & \text{(Mode B)} \end{cases} = n(r + 1) = p_0,
   $$
   and every row site $(i, j)$ receives exact total incoming $y$-degree
   $$
   \sum_{i' \in \mathbb{Z}/g\mathbb{Z}} \mu_{i'}\big((i, j)\big) = \mu_{\mathrm{h}} + \begin{cases} 1 & \text{(Mode A)} \\ 2 & \text{(Mode B)} \end{cases} = r,
   $$
   with incoming source-group multiset
   $$
   \mathcal{C}(i, j) := \begin{cases} \big\{\!\big\{(i - 1)^{r - 1},\; (i - j)^1\big\}\!\big\} & \text{(Mode A)}, \\[3pt] \big\{\!\big\{(i - 1)^{r - 2},\; (i - j)^1,\; (i - j - 1)^1\big\}\!\big\} & \text{(Mode B)}. \end{cases} \tag{CODE}
   $$
3. **Derivations and common joint $(x, y)$-bidegree multiset:** Set $P_i := [z^{\mu_i}] P_{R_i}(z)$ and $P := \prod_{i \in \mathbb{Z}/g\mathbb{Z}} P_i$. By the Leibniz rule and Step 1.1, $D_\varnothing P = 0$ and $\mathcal{U} P = 0$, with bidegree $p = q = g p_0 = g n(r + 1)$. Because the edge sets $E_i$ are pairwise disjoint, in **every** monomial of $P$, each row $u \in R_i$ has $x$-degree $b_u$ and $y$-degree $r + a_u$ (incoming $r$ plus outgoing $a_u$) as $(a_u, b_u)$ bijects onto $\mathcal{A}_k$, while each anchor $h_i$ has $x$-degree $0$ and $y$-degree $n$. Hence **every** monomial of $P$ (and therefore of $F := \sum_{\sigma \in S_N} \sigma P$) has uniform core floor $\min(r, n) = r$ and the exact common joint $(x, y)$-bidegree multiset $\mathbf{B}_{r, g}$ of eq. (B). By $S_N$-equivariance of $D_\varnothing$ and $\mathcal{U}$ and Lemma 1, $F$ satisfies $S_N$-invariance, (SYS), `(H2)`, `(MU)`, `(OFA)`, and `(TD)`.

#### Step 1.3. Explicit witness monomial $M$ and repaired 5-step noncancellation proof ($[M] F = g \cdot [M] P \ne 0$)
We construct a cyclically shift-invariant witness monomial $M$ of $P$ by fixing the **same** feature bijection $\pi : \{2, \dots, n + 1\} \xrightarrow{\sim} \mathcal{A}_k$, anchor allocation $u_j$, and non-anchor outgoing allocation $m_{j, (s, j')}$ in every group $i \in \mathbb{Z}/g\mathbb{Z}$:
1. **Feature assignment $\pi$:** Since $k = 3(r + 1) \ge 9$, we have $2k + 3 < \binom{k + 2}{2} = n$. Assign the $k + 1$ zero-$a$ features $\{(0, 0), \dots, (0, k)\}$ to the nonconsecutive interior indices $U_0 := \{3, 5, 7, \dots, 2k + 3\} \subset \{3, \dots, n\}$ (explicitly excluding **both** $j = 2$ and $j = n + 1$!). Assign the maximum-$a$ feature $(k, 0)$ to row $j = 2$, and assign the remaining $n - k - 2$ positive-$a$ features bijectively to $T_0 \setminus \{2\}$, where $T_0 := \{2, \dots, n + 1\} \setminus U_0$ ($|T_0| = n - k - 1$).
2. **Anchor allocation $u_j$:** Set $u_j := 0$ for $j \in U_0$ and $u_j := 1$ for $j \in T_0$, then increment $u_j$ by $+1$ on any $k + 1$ distinct rows $j \in T_0 \setminus \{2\}$ having $a_j \ge 2$ (possible since the number of features with $a \ge 2$ excluding $(k, 0)$ is $\binom{k}{2} - 1 \ge 35 > 10 = k + 1$ for all $k \ge 9$). Then $u_j \le a_j$ for all $j$, $u_j \ge 1 \iff a_j > 0$, $u_2 = 1$, and $\sum_{j = 2}^{n + 1} u_j = n$.
3. **Non-anchor allocation $m_{j, (s, j')}$:** The remaining non-anchor outgoing capacities $v_j := a_j - u_j \ge 0$ sum to $n(r + 1) - n = n r$, with $v_2 = k - 1 = 3r + 2$. Inside group $i + 1$, the tagged rows $T_{i+1} := \{(i + 1, j') : j' \in T_0\}$ receive total demand
   $$
   \mu_{\mathrm{h}} |T_0| = \mu_{\mathrm{h}}(n - k - 1) = \mu_{\mathrm{h}} \binom{3r + 4}{2} \ge \frac{(3r + 4)(3r + 3)}{2} > 3r + 2 = v_2 \qquad (\forall\, r \ge 2)
   $$
   (for instance $45 > 8$ at $r = 2$ in Mode A, and $78 > 11$ at $r = 3$ in Mode B). Allocate **all** $v_2 = 3r + 2$ outgoing non-anchor units of row $(i, 2)$ to tagged target slots in $T_{i+1}$, and allocate the remaining $n r - v_2$ outgoing capacities $\{v_j : j \in T_0 \setminus \{2\}\}$ arbitrarily across the remaining $n r - v_2$ column slots of $C_i \setminus \{h_i\}$ (matching all column demands $\mu_i(w)$ identically for every $i$).

Let $M$ be the resulting labeled monomial of $P$. For each $i \in \mathbb{Z}/g\mathbb{Z}$, set $T_i := \{(i, j) : j \in T_0\}$ and $U_i := \{(i, j) : j \in U_0\}$. Now suppose $\sigma \in S_N$ and $M'$ is **any** monomial occurring in $P$ such that $\sigma(M') = M$. We prove that $\sigma$ must be one of the $g$ cyclic group translations $T_c : h_i \mapsto h_{i + c},\; (i, j) \mapsto (i + c, j)$ ($c \in \mathbb{Z}/g\mathbb{Z}$).

- **Step 1 (Anchors are uniquely recognizable):** For every $r \ge 2$ ($k = 3r + 3$),
  $$
  n - (r + k) = \frac{(3r + 5)(3r + 4)}{2} - (4r + 3) = \frac{9r^2 + 19r + 14}{2} > 0.
  $$
  Hence in every monomial $M'$ of $P$, the anchors $\{h_0, \dots, h_{g-1}\}$ are the **unique** vertices of full degree $n$ (all row sites have full degree $\le r + k < n$). Therefore $\sigma(h_i) = h_{\tau(i)}$ for some bijection $\tau : \mathbb{Z}/g\mathbb{Z} \to \mathbb{Z}/g\mathbb{Z}$.

- **Step 2 (Tagged and untagged row blocks are uniquely recognizable):** In $M$, each anchor $h_{\tau(i)}$ has exactly $|T_0| = n - (k + 1)$ distinct neighbors, namely $T_{\tau(i)}$. In $M'$, only rows of $R_i$ with $a' > 0$ can be adjacent to $h_i$ (as $h_i$ occurs only in $E_i$), and there are exactly $n - (k + 1)$ such rows in $R_i$ (call this set $T'_i$, and put $U'_i := R_i \setminus T'_i$ for the $a' = 0$ rows of $M'$). Since $\sigma$ is a multigraph isomorphism $M' \to M$ sending $h_i \mapsto h_{\tau(i)}$, we must have $|N_{M'}(h_i)| = |T_{\tau(i)}| = n - (k + 1) = |T'_i|$, forcing $N_{M'}(h_i) = T'_i$ and hence
  $$
  \sigma(T'_i) = T_{\tau(i)} \qquad \forall\, i \in \mathbb{Z}/g\mathbb{Z}, \qquad\text{and}\qquad \sigma\!\left(\bigsqcup_{i \in \mathbb{Z}/g\mathbb{Z}} U'_i\right) = \bigsqcup_{i \in \mathbb{Z}/g\mathbb{Z}} U_i.
  $$

- **Step 3a (Undirected $g$-cycle recovery from heavy $s = 1$ edge bundles — repairing Catch #2):** For any distinct $i, i' \in \mathbb{Z}/g\mathbb{Z}$, let $e_{M'}(T'_i, T'_{i'})$ be the sum of multiplicities of all edges in $M'$ joining $T'_i$ to $T'_{i'}$. By antisymmetry of $S = \{1, \dots, s_{\max}\}$ modulo $g = 2 s_{\max} + 1$, every edge between $R_i$ and $R_{i + s}$ ($1 \le s \le s_{\max}$) comes exclusively from $P_i$ and has its $R_i$-endpoint in $T'_i$ (since $U'_i$ has $a' = 0$). Therefore, independent of the choice of monomial $M'$ of $P$:
  - at $s = 1$: every row of $T'_{i + 1}$ receives $\mu_{\mathrm{h}}$ units from $P_i$, so $e_{M'}(T'_i, T'_{i + 1}) = \mu_{\mathrm{h}} |T'_{i + 1}| = \mu_{\mathrm{h}}(n - k - 1) \ge 45$;
  - at $2 \le s \le s_{\max}$: $P_i$ sends at most $1$ total unit (Mode A) or $2$ total units (Mode B) to all of $R_{i + s}$, so $e_{M'}(T'_i, T'_{i + s}) \le 2$.
  Since $e_M(T_{\tau(i)}, T_{\tau(i')}) = e_{M'}(T'_i, T'_{i'})$ and $45 > 2$, we obtain $\tau(i') - \tau(i) \equiv \pm 1 \pmod g \iff i' - i \equiv \pm 1 \pmod g$. Thus $\tau \in \operatorname{Aut}(C_g) = D_g$: either a cyclic translation $\tau(i) = i + c$ or a dihedral reversal $\tau(i) = c - i \pmod g$.

- **Step 3b (Eliminating every dihedral reversal $\tau(i) = c - i$ — two independent proofs):**
  - *Proof (i) — Universal one-line max-outdegree argument (both Mode A $r \ge 2$ and Mode B $r \ge 3$):* Suppose $\tau(i) = c - i \pmod g$. Consider the tagged vertex $v^* := (0, 2) \in T_0$ in $M$. By construction, $v^*$ has $v_2 = 3r + 2$ edges (counted with multiplicity) joining it to $T_1$. Applying $\sigma^{-1}$ (which maps $T_y \to T'_{c - y}$), the vertex $v' := \sigma^{-1}(v^*) \in T'_c$ has **$3r + 2$ edges** in $M'$ joining it to $T'_{c - 1}$. Because $c - (c - 1) \equiv +1 \in S$, every edge in $M'$ between $R_{c - 1}$ and $R_c$ comes from $P_{c - 1}$ and is **incoming** to $v' \in R_c$. Yet every row vertex in every monomial $M'$ of $P$ has total incoming degree $r$ (and only $\mu_{\mathrm{h}} \le r - 1$ from group $c - 1$), contradicting $3r + 2 > r$!
  - *Proof (ii) — Independent untagged-row chirality argument (Mode B $r \ge 3$, requiring no non-anchor allocation constraint on $v^*$):* Suppose $\tau(i) = c - i \pmod g$ in Mode B, and pick any untagged vertex $u = (i_0, j_0) \in U_{i_0}$ with $j_0 \ge 3$ (which holds for all $k + 1$ vertices of $U_{i_0}$). Because $u$ has $a = 0$, every edge incident to $u$ in $M$ is incoming from a tagged vertex, so its tagged-neighbor group multiset is $\mathcal{C}(i_0, j_0) = \{(i_0 - 1)^{r - 2}, (i_0 - j_0)^1, (i_0 - j_0 - 1)^1\}$. Under $\sigma^{-1}$, $u' := \sigma^{-1}(u) = (i', j') \in U'_{i'}$ is untagged in $M'$, so its tagged-neighbor group multiset in $M'$ must satisfy
    $$
    \big\{\!\big\{(c - i_0 + 1)^{r - 2},\; c - i_0 + j_0,\; c - i_0 + j_0 + 1\big\}\!\big\} = \big\{\!\big\{(i' - 1)^{r - 2},\; i' - j',\; i' - j' - 1\big\}\!\big\} \pmod{2n + 5}.
    $$
    If $r \ge 4$, matching the unique element of multiplicity $r - 2 \ge 2$ gives $i' - 1 \equiv c - i_0 + 1$, leaving $\{1 - j', -j'\} \equiv \{j_0 - 1, j_0\} \pmod{2n + 5}$, impossible since $1 - j', -j' \in [-n - 1, -1]$ and $j_0 - 1, j_0 \in [2, n + 1]$ are disjoint modulo $2n + 5$. If $r = 3$, the three residues on the left have ordered $+1$-cyclic gaps $(j_0 - 1,\; 1,\; 2n + 5 - j_0)$ (with unique strictly largest gap $2n + 5 - j_0 \ge n + 4 > n \ge j_0 - 1 \ge 2 > 1$), whereas those on the right have ordered $+1$-cyclic gaps $(1,\; j' - 1,\; 2n + 5 - j')$ (unique strictly largest gap $2n + 5 - j' \ge n + 4 > n$). Matching the two gaps immediately following the unique largest gap forces $(j_0 - 1, 1) = (1, j' - 1)$, hence $j_0 = 2$, contradicting $j_0 \ge 3$!

  Thus $\tau(i) = i + c \pmod g$ for some $c \in \mathbb{Z}/g\mathbb{Z}$.

- **Step 4 (Exact recovery of every row $(i, j)$ from its incoming code):** First check that the $g n$ incoming multisets $\mathcal{C}(i, j)$ in (CODE) are **pairwise distinct** across all $(i, j) \in (\mathbb{Z}/g\mathbb{Z}) \times \{2, \dots, n + 1\}$:
  - *Mode A ($r \ge 3$):* $\mu_{\mathrm{h}} = r - 1 \ge 2 > 1$ uniquely identifies $i - 1 \pmod g$ (hence $i$), and the remaining entry $i - j \pmod g$ uniquely identifies $j \in \{2, \dots, n + 1\}$.
  - *Mode A ($r = 2$):* $\mathcal{C}(i, j) = \{i - j,\; i - 1\} \subset \mathbb{Z}/(2n + 3)\mathbb{Z}$ has $+1$-arc from $i - j$ to $i - 1$ of length $j - 1 \in [1, n]$ and complementary $+1$-arc of length $2n + 4 - j \in [n + 3, 2n + 2]$. Since $n < n + 3$, the unique $+1$-short arc uniquely identifies both its terminal endpoint $i - 1$ (hence $i$) and its length $j - 1$ (hence $j$).
  - *Mode B ($r \ge 4$):* $\mu_{\mathrm{h}} = r - 2 \ge 2 > 1$ uniquely identifies $i - 1 \pmod g$ (hence $i$), and $\{i - j, i - j - 1\} \pmod{2n + 5}$ uniquely identifies $j \in \{2, \dots, n + 1\}$ (no wraparound as $2 \le j \le n + 1 < 2n + 5$).
  - *Mode B ($r = 3$):* $\mathcal{C}(i, j) = \{i - j - 1,\; i - j,\; i - 1\} \subset \mathbb{Z}/(2n + 5)\mathbb{Z}$ has ordered $+1$-cyclic gaps $(1,\; j - 1,\; 2n + 5 - j)$, where $2n + 5 - j \ge n + 4 > n \ge \max(1, j - 1)$ is strictly the unique largest gap; hence the element immediately preceding the largest gap is uniquely $i - 1$ (giving $i$) and the largest gap $2n + 5 - j$ uniquely determines $j$ (even for $j = 2$!).

  Now let $v = (i + c, j)$ be **any** row vertex of $M$ and put $v' := \sigma^{-1}(v) = (i', j')$:
  - If $v \in U_{i + c}$ is untagged: every edge incident to $v$ in $M$ goes to a tagged vertex (with group multiset $\mathcal{C}(i + c, j)$), and $v' \in U'_{i'}$ is untagged in $M'$ (with tagged-neighbor group multiset $\mathcal{C}(i', j')$). Shifting by $\tau^{-1}(y) = y - c$ yields $\mathcal{C}(i', j') = \mathcal{C}(i, j)$, forcing $(i', j') = (i, j)$!
  - If $v \in T_{i + c}$ is tagged: by Step 2, $v' \in T'_i$, so $i' = i$. Consider all edges in $M$ joining $v$ to $\bigsqcup_{s = 1}^{s_{\max}} T_{i + c - s}$. Because $\sigma^{-1}(T_{i + c - s}) = T'_{i - s}$ and $S \cap (-S) = \varnothing$, these correspond bijectively to all edges in $M'$ joining $v' \in T'_i$ to $\bigsqcup_{s = 1}^{s_{\max}} T'_{i - s}$, which are **precisely** all incoming edges to $v'$ in $M'$ (every incoming edge comes from a tagged vertex in $T'_{i - s}$, while every outgoing edge goes to $h_i$ or $R_{i + s'}$ with $s' \in S$). Shifting by $-c$ again yields $\mathcal{C}(i, j') = \mathcal{C}(i, j)$, forcing $j' = j$!

  Therefore $\sigma(h_i) = h_{i + c}$ and $\sigma(i, j) = (i + c, j)$ on **every** vertex of $Z_0$, i.e., $\sigma = T_c$ uniquely!

- **Step 5 (Uniqueness of determinant expansion, sign character, and $[M] F = g \cdot [M] P \ne 0$):**
  First, inside $P = \prod_{i \in \mathbb{Z}/g\mathbb{Z}} P_i$, **no two determinant/multinomial choices can produce the same $(x, y)$-monomial**: because the edge sets $E_i$ are pairwise disjoint, any monomial $M$ occurring in $P$ uniquely determines the exact edge-multiplicity matrix $(m_{u, w})_{u \in R_i, w \in C_i}$ in every factor $P_i$, hence uniquely determines $a_u = \sum_{w \in C_i} m_{u, w}$ (while the $x$-exponent gives $b_u$) and thus uniquely determines the bijection $\pi_i : R_i \to \mathcal{A}_k$ in every factor $P_i$. Consequently,
  $$
  [M] P = \left(\operatorname{sgn}(\pi) \prod_{j = 2}^{n + 1} \frac{a_j!}{u_j! \prod_{(s, j')} m_{j, (s, j')}!}\right)^g \ne 0.
  $$
  Second, for every $c \in \mathbb{Z}/g\mathbb{Z}$, the cyclic translation $T_c$ maps the ordered row set $R_i = ((i, 2), \dots, (i, n + 1))$ in exact order onto $R_{i + c}$ and maps $\mu_i$ onto $\mu_{i + c}$, hence $T_c(P_i) = P_{i + c}$ with sign $+1$ and therefore $T_c(P) = \prod_i P_{i + c} = P$ identically. Since Steps 1–4 proved that $[M](\sigma P) = 0$ for every $\sigma \notin \{T_c : c \in \mathbb{Z}/g\mathbb{Z}\}$, we conclude
  $$
  [M] F = \sum_{\sigma \in S_N} [M](\sigma P) = \sum_{c \in \mathbb{Z}/g\mathbb{Z}} [M](T_c P) = g \cdot [M] P \ne 0,
  $$
  proving $F \ne 0$. $\square$

---

### Step 2. Proof of Theorem 2 (Level-Run Load Ceiling & Single-Step-Run Rigidity)

#### Step 2.1. Proof of Part 1 (Level-Run Load Ceiling — eq. (LR))
We prove $\partial_{x_u}^{s + 1} F_\Delta = 0$ whenever $\Delta \in S_{Z_0} \cdot \mathbf{D}$ and $\ell_{\mathbf{D}}(\Delta_u) = s$, by induction on $s \ge 0$. Recall that $\partial_{x_v}$ maps $F_{\Delta'}$ into full-degree vector $\Delta' - e_v$.
- **Base case $s = 0$:** Here $D := \Delta_u$ satisfies $D - 1 \notin \mathbf{D}$. Extracting the $(\Delta - e_u)$-graded component of $D_\varnothing F = 0$ gives
  $$
  0 = \partial_{x_u} F_\Delta + \sum_{v \in Z_0 \setminus \{u\}} \partial_{x_v} F_{\Delta - e_u + e_v}.
  $$
  For every $v \ne u$, $(\Delta - e_u + e_v)_u = D - 1 \notin \mathbf{D}$, so $\Delta - e_u + e_v \notin S_{Z_0} \cdot \mathbf{D}$ and $F_{\Delta - e_u + e_v} = 0$. Hence $\partial_{x_u} F_\Delta = 0$.
- **Inductive step ($s \ge 1$):** Assume (LR) holds whenever $\ell_{\mathbf{D}} < s$, and let $D := \Delta_u$ satisfy $\ell_{\mathbf{D}}(D) = s$ (so $D - 1, \dots, D - s \in \mathbf{D}$ and $D - s - 1 \notin \mathbf{D}$). Extracting the $(\Delta - (s + 1) e_u)$-graded component of $D_\varnothing^{s + 1} F = 0$ gives
  $$
  0 = \sum_{(v_1, \dots, v_{s + 1}) \in Z_0^{s + 1}} \partial_{x_{v_1}} \cdots \partial_{x_{v_{s + 1}}} F_{\Delta'}, \qquad \Delta' := \Delta - (s + 1) e_u + \sum_{t = 1}^{s + 1} e_{v_t}.
  $$
  For a tuple $(v_1, \dots, v_{s + 1})$, put $m := |\{t : v_t = u\}| \in \{0, 1, \dots, s + 1\}$, so $\Delta'_u = D - (s + 1 - m)$.
  - If $m = 0$: $\Delta'_u = D - s - 1 \notin \mathbf{D}$, so $F_{\Delta'} = 0$.
  - If $1 \le m \le s$: $\Delta'_u = D - (s + 1 - m) \in \{D - s, \dots, D - 1\}$ has downward run length $\ell_{\mathbf{D}}(\Delta'_u) = s - (s + 1 - m) = m - 1 < s$. By the induction hypothesis, $\partial_{x_u}^m F_{\Delta'} = 0$; since $u$ occurs $m$ times among $(v_1, \dots, v_{s + 1})$ and partial derivatives commute, $\partial_{x_{v_1}} \cdots \partial_{x_{v_{s + 1}}} F_{\Delta'} = 0$.
  - Only $m = s + 1$ ($v_1 = \dots = v_{s + 1} = u$, $\Delta' = \Delta$) survives, giving $\partial_{x_u}^{s + 1} F_\Delta = 0$.

Hence every $(\alpha, \beta) \in \operatorname{supp}(F_\Delta)$ satisfies $\alpha_u \le \ell_{\mathbf{D}}(\Delta_u)$. If all $\ell_{\mathbf{D}}(D) = 0$, then $\alpha = \mathbf{0}$, contradicting $q \ge 1$.

#### Step 2.2. Proof of Part 2 (Positive Single-Step-Run Rigidity, $D_* \ge 1$)
Suppose for contradiction that $F \ne 0$ satisfies $D_\varnothing F = 0$ and $\mathcal{U} F = 0$ (hence $\mathcal{H}_\varnothing F = 0$ by Lemma 1), with bidegree $(q, p)$ ($q \ge 1, p \ge 1$) and common FDS $\mathbf{D}$ having unique consecutive pair $\{D_*, D_* + 1\}$ ($D_* \ge 1$) and isolated companion levels $\mathbf{M} := \operatorname{set}(\mathbf{D}) \setminus \{D_*, D_* + 1\}$ (so $M - 1 \notin \mathbf{D}$ and $M + 1 \notin \mathbf{D}$ for every $M \in \mathbf{M}$; in particular $D_* - 1 \notin \mathbf{D}$ and $D_* + 2 \notin \mathbf{D}$).

1. **Exact partition of $Z_0$ on every monomial $(\alpha, \beta) \in \operatorname{supp}(F)$:** By Part 1, $\ell_{\mathbf{D}}(D_* + 1) = 1$ while $\ell_{\mathbf{D}}(D) = 0$ for all $D \in \mathbf{D} \setminus \{D_* + 1\}$. Thus $F$ is **multiaffine in $x$** ($\alpha_u \in \{0, 1\}$ for all $u \in Z_0$), and every $(\alpha, \beta) \in \operatorname{supp}(F_\Delta)$ partitions $Z_0 = S \sqcup A \sqcup W \sqcup H$, where:
   - $S := \operatorname{supp}(\alpha)$ ($|S| = q \ge 1$): $\Delta_v = D_* + 1$, $\alpha_v = 1$, $d_\beta(v) = D_*$;
   - $A := \{u \in Z_0 : \Delta_u = D_*\}$ ($|A| \ge 1$): $\alpha_u = 0$, $d_\beta(u) = D_*$;
   - $W := \{w \notin S : \Delta_w = D_* + 1\}$: $\alpha_w = 0$, $d_\beta(w) = D_* + 1$;
   - $H := \{h \in Z_0 : \Delta_h \in \mathbf{M}\}$: $\alpha_h = 0$, $d_\beta(h) = \Delta_h \in \mathbf{M}$.

   Put $Z_*(\alpha, \beta) := S \sqcup A$ (the exact set of sites with core degree $D_*$ and full degree $\in \{D_*, D_* + 1\}$).

2. **Three exact local differential identities:**
   - For every $\alpha$ and every $v \in S(\alpha)$, since $M_{\{v\}} = \max_{\operatorname{supp}(F)} \tilde{\alpha}_v \le 1 = \alpha_v$, Paper #20 Theorem 1 Part 1 (from $\mathcal{U} F = 0$ alone) gives **$\mathcal{D}_v F_\alpha(y) = 0$** (where $F_\alpha(y) := [x^\alpha] F$).
   - From $\mathcal{H}_\varnothing F = 0$, **$\mathcal{H}_\varnothing F_\alpha(y) = 0$** for every $\alpha$.
   - For every $\Delta \in S_{Z_0} \cdot \mathbf{D}$ and every $u \in A(\Delta)$ (so $\Delta_u = D_*$ with $D_* - 1 \notin \mathbf{D}$), extracting $[\text{full-deg} = \Delta - e_u](\mathcal{U} F) = \sum_{v \in Z_0} \mathcal{U}_v F_{\Delta - e_u + e_v} = 0$ (where $\mathcal{U}_v = \sum_{w \ne v} x_w \partial_{y_{vw}}$) kills every $v \ne u$ (since $(\Delta - e_u + e_v)_u = D_* - 1 \notin \mathbf{D}$), giving **$\mathcal{U}_u F_\Delta = 0$**.

3. **Zero edges inside $Z_*$ and zero edges between $Z_*$ and $H$:** Fix any $(\alpha, \beta) \in \operatorname{supp}(F_\Delta)$:
   - *No edge $\{v, z_2\}$ with $v \in S$ and $z_2 \in S \cup A \cup H$:* Put $\beta' := \beta - \{\{v, z_2\}\}$ and extract $[y^{\beta'}](\mathcal{D}_v F_\alpha) = 0$. For any $z \in Z_0 \setminus \{v, z_2\}$, in $\tilde{\beta} := \beta' + \{\{v, z\}\}$ the site $z_2$ has $d_{\tilde{\beta}}(z_2) = d_\beta(z_2) - 1$ with unchanged $\alpha_{z_2}$: if $z_2 \in S$, then $\tilde{\Delta}_{z_2} = D_*$ while $\alpha_{z_2} = 1$, contradicting $\ell_{\mathbf{D}}(D_*) = 0$; if $z_2 \in A$, then $\tilde{\Delta}_{z_2} = D_* - 1 \notin \mathbf{D}$; if $z_2 \in H$, then $\tilde{\Delta}_{z_2} = \Delta_{z_2} - 1 \notin \mathbf{D}$. Thus only $z = z_2$ survives, forcing $m_\beta(v z_2) c(\alpha, \beta) = 0$, contradiction.
   - *No edge $\{u_1, u_2\}$ with $u_1 \in A$ and $u_2 \in A \cup H$:* Since BOTH $\Delta_{u_1} - 1 \notin \mathbf{D}$ and $\Delta_{u_2} - 1 \notin \mathbf{D}$, extracting $[\text{full-deg} = \Delta - e_{u_1} - e_{u_2}](\mathcal{H}_\varnothing F) = \sum_{\{a, b\}} \partial_{y_{ab}} F_{\Delta - e_{u_1} - e_{u_2} + e_a + e_b} = 0$ kills every $\{a, b\} \ne \{u_1, u_2\}$ (at least one of $u_1, u_2$ drops to $\Delta_{u_i} - 1 \notin \mathbf{D}$), yielding $\partial_{y_{u_1 u_2}} F_\Delta = 0$.

   Consequently, every edge of $\beta$ incident to $Z_* = S \sqcup A$ has its other endpoint in $W$!

4. **Three exact single-edge transitions:** Fix any $(\alpha, \beta) \in \operatorname{supp}(F_\Delta)$ and any edge $e = \{z_0, w_1\} \in \beta$ with $z_0 \in Z_* = S \sqcup A$ and $w_1 \in W$; put $\beta' := \beta - \{e\}$.
   - **(T1) If $z_0 \in S$:** Extract $[y^{\beta'}](\mathcal{D}_{z_0} F_\alpha) = 0 = \sum_{z \ne z_0} (m_{\beta'}(z_0 z) + 1) c(\alpha, \beta' + \{z_0, z\})$. For $\tilde{\beta} := \beta' + \{z_0, z\} \in \operatorname{supp}(F_\alpha)$ with $z \ne w_1$: $z \in S \setminus \{z_0\}$ gives $\tilde{\Delta}_z = D_* + 2 \notin \mathbf{D}$; $z \in W \setminus \{w_1\}$ gives $\tilde{\Delta}_z = D_* + 2 \notin \mathbf{D}$; $z \in H$ gives $\tilde{\Delta}_z = \Delta_z + 1 \notin \mathbf{D}$ (by isolation of $\mathbf{M}$). Since the $z = w_1$ term is $m_\beta(e) c(\alpha, \beta) \ne 0$, **there exists $z \in A$ with $(\alpha, \beta' + \{z_0, z\}) \in \operatorname{supp}(F)$**, having $Z_*(\alpha, \tilde{\beta}) = (Z_* \setminus \{z\}) \cup \{w_1\}$ and unchanged $H$.
   - **(T2) If $z_0 \in A$ (via $\mathcal{H}_\varnothing F_\alpha = 0$):** Extract $[y^{\beta'}](\mathcal{H}_\varnothing F_\alpha) = 0$. Since $\alpha_{z_0} = 0$ and $d_{\beta'}(z_0) = D_* - 1 \notin \mathbf{D}$, every added edge $\{a, b\}$ must contain $z_0$, i.e. $\{a, b\} = \{z_0, z\}$. By the identical degree checks as in (T1), **there exists $z \in A \setminus \{z_0\}$ with $(\alpha, \beta' + \{z_0, z\}) \in \operatorname{supp}(F)$**, having $Z_*(\alpha, \tilde{\beta}) = (Z_* \setminus \{z\}) \cup \{w_1\}$ and unchanged $H$.
   - **(T3) If $z_0 \in A$ (via $\mathcal{U}_{z_0} F_\Delta = 0$):** Extract $[x^{\alpha + e_{w_1}} y^{\beta'}](\mathcal{U}_{z_0} F_\Delta) = 0 = \sum_{v \ne z_0:\, (\alpha + e_{w_1})_v \ge 1} (m_{\beta'}(z_0 v) + 1) c(\alpha + e_{w_1} - e_v, \beta' + \{z_0, v\})$. Since $(\alpha + e_{w_1})_v \ge 1 \iff v \in S \cup \{w_1\}$, and $v = w_1$ gives $m_\beta(e) c(\alpha, \beta) \ne 0$, **there exists $v \in S$ with $(\alpha + e_{w_1} - e_v, \beta' + \{z_0, v\}) \in \operatorname{supp}(F_\Delta)$**, having $Z_*(\tilde{\alpha}, \tilde{\beta}) = (Z_* \setminus \{v\}) \cup \{w_1\}$ and unchanged $H$.

5. **Elimination of all bad walks and component-size descent:** Call an alternating sequence $\gamma = (v_0, e_1, v_1, \dots, e_\ell, v_\ell)$ ($\ell \ge 1$) of vertices and $\ell$ distinct edge-occurrences of $\beta$ (with $e_t = \{v_{t-1}, v_t\}$) a **bad walk** in $(\alpha, \beta)$ if $v_0 \in Z_*(\alpha, \beta)$, $v_\ell \in Z_*(\alpha, \beta) \cup H(\alpha, \beta)$, and $v_1, \dots, v_{\ell - 1} \in W(\alpha, \beta)$.
   - *Claim: No $(\alpha, \beta) \in \operatorname{supp}(F)$ admits a bad walk.* Suppose otherwise, and choose $(\alpha, \beta) \in \operatorname{supp}(F)$ and a bad walk $\gamma$ **minimizing $\ell \ge 1$**. By Item 3, $\ell \ge 2$, so $v_1 \in W$ (and $v_1 \notin \{v_2, \dots, v_{\ell - 1}\}$ by minimality of $\ell$). Reversing $\gamma$ if $v_0 \in S$ and $v_\ell \in A$, we fall into one of three exhaustive cases:
     - $v_0 \in S$, $v_\ell \in S \cup H$: apply (T1) to $e_1 = \{v_0, v_1\}$ to get $(\alpha, \tilde{\beta}) \in \operatorname{supp}(F)$ removing $u^* = z \in A$ from $Z_*$ and adding $v_1$ to $Z_*$;
     - $v_0 \in A$, $v_\ell \in A \cup H$: apply (T3) to $e_1 = \{v_0, v_1\}$ to get $(\tilde{\alpha}, \tilde{\beta}) \in \operatorname{supp}(F)$ removing $u^* = v \in S$ from $Z_*$ and adding $v_1$ to $Z_*$;
     - $v_0 \in A$, $v_\ell \in S$: apply (T2) to $e_1 = \{v_0, v_1\}$ to get $(\alpha, \tilde{\beta}) \in \operatorname{supp}(F)$ removing $u^* = z \in A \setminus \{v_0\}$ from $Z_*$ and adding $v_1$ to $Z_*$.
     In **every** case, $u^* \ne v_\ell$ and $u^* \notin \{v_1, \dots, v_{\ell - 1}\} \subseteq W$, while $e_2, \dots, e_\ell$ remain $\ell - 1$ distinct edge-occurrences of $\beta - \{e_1\} \subset \tilde{\beta}$. Thus $(v_1, e_2, v_2, \dots, e_\ell, v_\ell)$ is a bad walk in $(\tilde{\alpha}, \tilde{\beta})$ of length $\ell - 1 < \ell$, contradicting minimality!
   - *Final contradiction (component-size descent):* Since no bad walk exists, for every $(\alpha, \beta) \in \operatorname{supp}(F)$ and every $z_0 \in Z_*(\alpha, \beta)$, the connected component $C_\beta(z_0)$ of $z_0$ in $\beta$ contains **no** vertex of $(Z_* \setminus \{z_0\}) \cup H$, and **every** edge incident to $z_0$ is simple and is a **bridge** of $C_\beta(z_0)$ (any parallel edge or cycle through $z_0$ yields a bad walk from $z_0$ back to $z_0$). Choose $(\alpha, \beta) \in \operatorname{supp}(F)$ and $z_0 \in Z_*(\alpha, \beta)$ **minimizing $|V(C_\beta(z_0))|$**. Because $d_\beta(z_0) = D_* \ge 1$, pick any edge $e = \{z_0, w_1\} \in \beta$. Removing the bridge $e$ splits $C_\beta(z_0)$ into two disjoint components $K_{z_0} \ni z_0$ and $K_{w_1} \ni w_1$, with $|V(K_{w_1})| \le |V(C_\beta(z_0))| - 1$. Apply (T1) (if $z_0 \in S$) or (T3) (if $z_0 \in A$) to obtain $(\tilde{\alpha}, \tilde{\beta}) \in \operatorname{supp}(F)$ with $\tilde{\beta} = \beta - \{e\} + \{z_0, u^*\}$ ($u^* \in Z_* \setminus \{z_0\}$) and $w_1 \in Z_*(\tilde{\alpha}, \tilde{\beta})$. Because $u^* \in Z_* \setminus \{z_0\}$ lies outside $C_\beta(z_0)$, adding $\{z_0, u^*\}$ does not touch $K_{w_1}$; hence $C_{\tilde{\beta}}(w_1) = K_{w_1}$ has $|V(C_{\tilde{\beta}}(w_1))| < |V(C_\beta(z_0))|$, contradicting minimality! Therefore $F = 0$.

#### Step 2.3. Proof of Part 3 (Sharpness at $D_* = 0$)
- *Non-$S_N$-invariant witness (exact dimension $= 3$, completely computer-free):* At $N = 4$, for each $h \in \{1, 2, 3, 4\}$ with $\{i < j < k\} = \{1, 2, 3, 4\} \setminus \{h\}$, the polynomial $L_h(x, y) = (x_j - x_k) y_{hi} + (x_k - x_i) y_{hj} + (x_i - x_j) y_{hk}$ (agreeing with Paper #20 Step 5.1 up to the sign $(-1)^{h - 1}$) satisfies $D_\varnothing L_h = \mathcal{U} L_h = 0$, has common FDS $(0^1, 1^3)$, and obeys $\sum_{h = 1}^4 (-1)^h L_h = 0$. Moreover, $L_1, L_2, L_3$ are linearly independent since $y_{14}, y_{24}, y_{34}$ occur exclusively in $L_1, L_2, L_3$ respectively among $\{L_1, L_2, L_3\}$, so $\dim \ge 3$. Conversely, every $F$ at $N = 4, \mathbf{D} = (0^1, 1^3), q = p = 1$ is supported on the $12$ monomials $x_a y_{bc}$ ($a \notin \{b, c\}$). Extracting $[y_{bc}](D_\varnothing F) = 0$ forces opposite coefficients on the two sites outside $\{b, c\}$, yielding the $6$-dimensional subspace
  $$
  F = f_{12}(x_3 - x_4)y_{12} + f_{13}(x_4 - x_2)y_{13} + f_{14}(x_2 - x_3)y_{14} + f_{23}(x_1 - x_4)y_{23} + f_{24}(x_3 - x_1)y_{24} + f_{34}(x_1 - x_2)y_{34}.
  $$
  Extracting $[x_1 x_2]$, $[x_1 x_3]$, and $[x_1 x_4]$ from $\mathcal{U} F = 0$ yields the $3 \times 3$ non-singular system ($\det = -2$)
  $$
  f_{23} - f_{24} = f_{13} - f_{14}, \qquad -f_{23} - f_{34} = f_{12} - f_{14}, \qquad -f_{24} + f_{34} = f_{12} - f_{13},
  $$
  which solves uniquely as $f_{23} = f_{13} - f_{12}$, $f_{24} = f_{14} - f_{12}$, $f_{34} = f_{14} - f_{13}$. Hence $\dim \le 3$, proving that $\{L_1, L_2, L_3, L_4\}$ spans the exact $3$-dimensional solution space!
- *$S_N$-invariant vanishing ($D_\varnothing F = 0$ alone):* Suppose $\mathbf{D} = (0^{m_1}, 1^{m_2}) \sqcup \mathbf{M}$ ($m_1 \ge 1$, every $M \in \mathbf{M}$ isolated so $M \ge 3$) and $F \ne 0$ is $S_N$-invariant of $x$-degree $q \ge 1$ with $D_\varnothing F = 0$. By Part 1, every $(\alpha, \beta) \in \operatorname{supp}(F)$ has $\alpha_u \in \{0, 1\}$ with $\operatorname{supp}(\alpha) \subseteq I(\beta) := \{u \in Z_0 : d_\beta(u) = 0\}$, where $|I(\beta)| = m_1 + q$. Fix any $\beta$ occurring in $\operatorname{supp}(F)$. Every permutation $\pi \in S_{I(\beta)}$ (fixing $Z_0 \setminus I(\beta)$ pointwise) fixes $\beta$; hence by $S_N$-invariance of $F$, $c(\alpha, \beta) = c_\beta$ is constant across all $\binom{m_1 + q}{q}$ subsets $\operatorname{supp}(\alpha) \in \binom{I(\beta)}{q}$, so $[y^\beta] F = c_\beta \, e_q(x_u : u \in I(\beta))$. Applying $D_\varnothing$ gives $0 = D_\varnothing([y^\beta] F) = c_\beta (m_1 + 1) e_{q - 1}(x_u : u \in I(\beta))$, forcing $c_\beta = 0$ (as $m_1 \ge 1$), contradiction. $\square$

---

### Step 3. Proof of Theorem 3 (Two-Orbit Common-FDS Rigidity & Universal $r \ge 1$ Obstructions)

#### Step 3.1. Proof of Part 1 ($D_\varnothing F = 0$ alone)
Suppose $F \ne 0$ is $S_N$-invariant ($q \ge 1, p \ge 1$), supported on at most two $S_N$-orbits, and satisfies $D_\varnothing F = 0$. Because $S_N$-invariance forces the monomial coefficient $c(\alpha, \beta)$ to be constant on each $S_N$-orbit, write $F = c_1 \Sigma_{\mathcal{O}_1} + c_2 \Sigma_{\mathcal{O}_2}$ (allowing $c_2 = 0$ if only one orbit occurs, with $c_1 \ne 0$).
1. **Two orbits, opposite signs, and single unrooted core:** Pick any $(\alpha_1, \beta_1) \in \mathcal{O}_1$ and any $u \in Z_0$ with $(\alpha_1)_u \ge 1$ (since $q \ge 1$). Extracting $[x^{\alpha_1 - e_u} y^{\beta_1}](D_\varnothing F) = 0$ yields
   $$
   0 = \sum_{v \in Z_0} \big((\alpha_1 - e_u)_v + 1\big) \, c(\alpha_1 - e_u + e_v,\; \beta_1). \tag{D1}
   $$
   The summand $v = u$ equals $(\alpha_1)_u c_1 \ne 0$, and every multiplier $((\alpha_1 - e_u)_v + 1)$ is strictly positive ($\ge 1$). Hence some $v \ne u$ must have $c(\alpha_1 - e_u + e_v, \beta_1)$ of the **opposite** sign to $c_1$. This forces $c_2 \ne 0$, **$c_1 c_2 < 0$**, and $(\alpha_1 - e_u + e_v, \beta_1) \in \mathcal{O}_2$ — proving immediately that $\mathcal{O}_1$ and $\mathcal{O}_2$ share the **exact same unrooted core** $\beta_2 \cong \beta_1 =: \mathcal{B}$!
2. **Orbit-size balance (BAL) and equal orbit-total loads for $q \ge 2$:** Fix a labeled core $\beta \cong \mathcal{B}$ with automorphism group $\Gamma := \operatorname{Aut}(\beta) \le S_N$, and set $F^\beta(x) := [y^\beta] F(x, y)$. Because $D_\varnothing$ does not touch $y$, $D_\varnothing F^\beta = 0$. The support of $F^\beta$ consists of the two disjoint $\Gamma$-orbits $\Gamma \cdot \alpha_1$ and $\Gamma \cdot \alpha_2$, so
   $$
   F^\beta(x) = c_1 \sum_{\alpha \in \Gamma \cdot \alpha_1} x^\alpha + c_2 \sum_{\alpha \in \Gamma \cdot \alpha_2} x^\alpha.
   $$
   Since $D_\varnothing F^\beta = 0$ and $F^\beta$ is homogeneous of degree $q \ge 1$, translation invariance gives $F^\beta(x + s \mathbf{1}) = F^\beta(x)$ identically in $s$. Evaluating at $x = \mathbf{0}, s = 1$ gives $0 = F^\beta(\mathbf{1}) = c_1 |\Gamma \cdot \alpha_1| + c_2 |\Gamma \cdot \alpha_2|$, proving (BAL).

   Now assume **$q \ge 2$**, fix any $\Gamma$-orbit $\mathcal{O} \subseteq Z_0$, let $e_{\mathcal{O}} \in \{0, 1\}^{Z_0}$ be its indicator vector, and let $q_i := \sum_{h \in \mathcal{O}} (\alpha_i)_h$ ($i = 1, 2$) be the total load on $\mathcal{O}$ (constant on $\Gamma \cdot \alpha_i$). Using (BAL),
   $$
   F^\beta(e_{\mathcal{O}} + s \mathbf{1}) = c_1 |\Gamma \cdot \alpha_1| \Big[(1 + s)^{q_1} s^{q - q_1} - (1 + s)^{q_2} s^{q - q_2}\Big].
   $$
   Because $F^\beta(e_{\mathcal{O}} + s \mathbf{1}) = F^\beta(e_{\mathcal{O}})$ is independent of $s$ and **$q - 1 \ge 1$**, the coefficient of $s^{q - 1}$ must vanish: $c_1 |\Gamma \cdot \alpha_1| (q_1 - q_2) = 0$, hence **$q_{\mathcal{O}}(\alpha_1) = q_{\mathcal{O}}(\alpha_2)$** for every $\Gamma$-orbit $\mathcal{O}$.
3. **Identical contiguous orbit-load histograms and twin-orbit exclusion ($q \ge 2$, common FDS):** Fix any $\Gamma$-orbit $\mathcal{O}$ and any $u \in \mathcal{O}$ with $(\alpha_1)_u \ge 1$. By (D1), there exists $v \ne u$ with $\alpha' := \alpha_1 - e_u + e_v \in \Gamma \cdot \alpha_2$. Since $q_{\mathcal{O}}(\alpha') = q_{\mathcal{O}}(\alpha_2) = q_{\mathcal{O}}(\alpha_1)$ while $u \in \mathcal{O}$, necessarily **$v \in \mathcal{O}$**. Because $u, v \in \mathcal{O}$ lie in the same $\operatorname{Aut}(\beta)$-orbit, they have identical core degree $d_\beta(u) = d_\beta(v) =: d_{\mathcal{O}}$. Because $(\alpha_1, \beta)$ and $(\alpha', \beta)$ share the same full-degree multiset $\mathbf{D}$ while differing only at $\{u, v\}$, we must have
   $$
   \big\{\!\big\{d_{\mathcal{O}} + (\alpha_1)_u - 1,\; d_{\mathcal{O}} + (\alpha_1)_v + 1\big\}\!\big\} = \big\{\!\big\{d_{\mathcal{O}} + (\alpha_1)_u,\; d_{\mathcal{O}} + (\alpha_1)_v\big\}\!\big\} \iff (\alpha_1)_v = (\alpha_1)_u - 1.
   $$
   Hence $\alpha' = \alpha_1 - e_u + e_v$ simply **swaps** the loads of $u$ and $v$ within $\mathcal{O}$ (leaving all other orbits unchanged). This proves simultaneously:
   - $\alpha_2$ (which is $\Gamma$-conjugate to $\alpha'$) has the **exact same** orbit-load histogram as $\alpha_1$ on every $\Gamma$-orbit $\mathcal{O}$;
   - for every $k \ge 1$ occurring in $\alpha_1|_{\mathcal{O}}$, $k - 1$ also occurs in $\alpha_1|_{\mathcal{O}}$, so by downward induction the load values on $\mathcal{O}$ form the contiguous interval $\{0, 1, \dots, k_{\max}(\mathcal{O})\}$;
   - no automorphism $\tau \in \Gamma$ fixing $Z_0 \setminus \{u, v\}$ can transpose $u$ and $v$ (else $\tau \cdot \alpha_1 = \alpha' \in \Gamma \cdot \alpha_2$, contradicting $\mathcal{O}_1 \ne \mathcal{O}_2$), proving Twin-Orbit Exclusion! In particular, the set of isolated vertices of $\mathcal{B}$ is a twin class (every transposition of two isolated vertices is in $\operatorname{Aut}(\mathcal{B})$), so $\alpha_u = 0$ on every isolated vertex.

#### Step 3.2. Proof of Part 2 ($\mathcal{U} F = D_\varnothing F = 0$, all $r \ge 1$)
Assume now $D_\varnothing F = \mathcal{U} F = 0$ and $r := \min_{h \in Z_0} d_{\mathcal{B}}(h) \ge 1$. Because every monomial of $F$ has core $\beta \cong \mathcal{B}$, $r$ is a uniform support-wide core floor for $F$.
- **Proof of (a):** By Paper #20 Theorem 2 ($\mathcal{U} F = 0$ + uniform floor $r$), $Z_{\min}(\mathcal{B})$ is independent in $\mathcal{B}$; since $p \ge 1$, $Z_{\min} \subsetneq Z_0$ (so $\mathcal{B}$ is non-regular). Fix any $h \in Z_0$ with $c_h := \sum_{i \in Z_{\min} \setminus \{h\}} m_{\mathcal{B}}(ih) \ge 1$ (which exists since $r \ge 1$ and $Z_{\min}$ is independent, so $h \notin Z_{\min}$). List the $c_h$ edge-occurrences joining $h$ to $Z_{\min}$ in $\beta_1$ as $e_1, \dots, e_{c_h}$ and put $\beta_{\mathrm{res}} := \beta_1 - \{\!\{e_1, \dots, e_{c_h}\}\!\}$. Extracting $[x^{\alpha_1} y^{\beta_{\mathrm{res}}}](\mathcal{D}_h^{c_h} F)$ gives a sum over $(z_1, \dots, z_{c_h}) \in (Z_0 \setminus \{h\})^{c_h}$ where every nonzero summand must restore the total core-degree deficit $c_h$ on $Z_{\min}$, forcing each $i \in Z_{\min}$ to be hit with exact multiplicity $m_{\mathcal{B}}(ih)$ and hence yielding $\tilde{\beta} = \beta_1$ uniquely! Thus $[x^{\alpha_1} y^{\beta_{\mathrm{res}}}](\mathcal{D}_h^{c_h} F) = \frac{c_h!}{\prod_i m_{\mathcal{B}}(ih)!} \big(\prod_i m_{\mathcal{B}}(ih)!\big) c_1 = c_h!\, c_1 \ne 0$, proving $\mathcal{D}_h^{c_h} F \ne 0$. By Lemma 1 Part 3 (`(OFA)`), necessarily $c_h \le q - r$, i.e. $q \ge r + c_h \ge r + 1 \ge 2$!
- **Proof of (b):** By $S_N$-invariance and Part 1 ($h_{\mathcal{O}}(\alpha_1) = h_{\mathcal{O}}(\alpha_2)$), $M_{\{i\}} := \max_{\operatorname{supp}(F)} \alpha_i = k_{\max}$ for every $i \in Z_0$. Paper #20 Theorem 1 Part 2 immediately gives $m_{\beta_1}(ij) = 0$ whenever $(\alpha_1)_i = k_{\max}$ and $j \in Z_{\min}(\mathcal{B})$.
- **Proof of (c):** Suppose $\mathcal{B}$ admits an $(r, r + 1)$-bridge path, and let $\rho := \rho(\mathcal{B}) \ge 2$ be its global minimum length. Let $\gamma = (u_0, u_1, \dots, u_\rho)$ be any shortest $(r, r + 1)$-bridge path in $\mathcal{B}_0 := \beta_1$ (so $u_0, u_\rho \in Z_{\min}$, $u_1, \dots, u_{\rho - 1} \in L_{\mathcal{B}}$). Put $\beta' := \mathcal{B}_0 - \{\{u_0, u_1\}\}$ and extract $[x^{\alpha_1} y^{\beta'}](\mathcal{H}_\varnothing F) = 0$:
  $$
  0 = \sum_{\{a, b\} \in \binom{Z_0}{2}} \big(m_{\beta'}(ab) + 1\big) \, c\big(\alpha_1,\; \beta' + \{\{a, b\}\}\big).
  $$
  Because $d_{\beta'}(u_0) = r - 1 < r$, every nonzero term must have $\{a, b\} = \{u_0, z\}$ ($z \ne u_0$). For $\tilde{\beta} := \beta' + \{\{u_0, z\}\} \cong \mathcal{B}$ with $z \ne u_1$, comparing degree multisets forces $d_{\mathcal{B}_0}(z) = r$, i.e. $z \in Z_{\min}(\mathcal{B}_0) \setminus \{u_0\}$, which yields $Z_{\min}(\tilde{\beta}) = (Z_{\min}(\mathcal{B}_0) \setminus \{z\}) \cup \{u_1\}$ and $L_{\tilde{\beta}} = (L_{\mathcal{B}_0} \setminus \{u_1\}) \cup \{z\}$.
  - If $m_{\mathcal{B}_0}(u_0 u_1) \ge 2$, then $\{u_0, u_1\} \in \beta' \subset \tilde{\beta}$ joins $u_0, u_1 \in Z_{\min}(\tilde{\beta})$, violating $Z_{\min}$-independence for every $z \in Z_{\min} \setminus \{u_0\}$ (forcing $c_1 = 0$, impossible). Hence **$m_{\mathcal{B}_0}(u_0 u_1) = 1$**.
  - If $z \in Z_{\min}(\mathcal{B}_0) \setminus \{u_0, u_\rho\}$, then $(u_1, u_2, \dots, u_\rho)$ is an $(r, r + 1)$-bridge path in $\tilde{\beta}$ of length $\rho - 1 < \rho$, contradicting $\tilde{\beta} \cong \mathcal{B}$.
  Hence **only $z = u_\rho$ survives**! Putting $\mathcal{B}_1 := \mathcal{B}_0 - \{\{u_0, u_1\}\} + \{\{u_0, u_\rho\}\}$, since $u_0, u_\rho \in Z_{\min}(\mathcal{B}_0)$ are nonadjacent in $\mathcal{B}_0$ we have $m_{\mathcal{B}_1}(u_0 u_\rho) = 1$, and the equation reduces to
  $$
  0 = 1 \cdot c(\alpha_1, \mathcal{B}_0) + 1 \cdot c(\alpha_1, \mathcal{B}_1) \quad \Longrightarrow \quad c(\alpha_1, \mathcal{B}_1) = -c(\alpha_1, \mathcal{B}_0) \ne 0.
  $$
  Because $c(\alpha_1, \mathcal{B}_0) \in \{c_1, c_2\}$ and $c(\alpha_1, \mathcal{B}_1) \in \{c_1, c_2\}$ with $c_1 c_2 < 0$, this immediately forces **$c_2 = -c_1$** (and by (BAL), $|\operatorname{Aut}(\mathcal{B}) \cdot \alpha_1| = |\operatorname{Aut}(\mathcal{B}) \cdot \alpha_2|$ and $|\mathcal{O}_1| = |\mathcal{O}_2|$). Moreover, in $\mathcal{B}_1 \cong \mathcal{B}$, the shifted path $(u_1, u_2, \dots, u_\rho, u_0)$ is again a shortest $(r, r + 1)$-bridge path of length $\rho$! Repeating this rotation step $t = 0, 1, \dots, \rho$ times (indices modulo $\rho + 1$) produces $\mathcal{B}_0, \mathcal{B}_1, \dots, \mathcal{B}_\rho, \mathcal{B}_{\rho + 1} = \mathcal{B}_0$ such that for every $t \in \{0, \dots, \rho\}$:
  - $m_{\mathcal{B}_t}(u_t u_{t + 1}) = 1$ (proving every edge of $\gamma$ is simple in $\mathcal{B}_0$),
  - $u_t \in Z_{\min}(\mathcal{B}_t)$, and $c(\alpha_1, \mathcal{B}_t) = (-1)^t c(\alpha_1, \mathcal{B}_0) \ne 0$.
  At $t = \rho + 1$, $c(\alpha_1, \mathcal{B}_0) = (-1)^{\rho + 1} c(\alpha_1, \mathcal{B}_0)$ forces $\rho + 1$ even, i.e. **$\rho \ge 3$ odd**! Finally, applying Max-Load Isolation (Paper #20 Theorem 1 Part 2) to $(\alpha_1, \mathcal{B}_t) \in \operatorname{supp}(F)$ along the edge $\{u_t, u_{t + 1}\}$ with $u_t \in Z_{\min}(\mathcal{B}_t)$ yields $(\alpha_1)_{u_{t + 1}} \le k_{\max} - 1$ for every $t = 0, \dots, \rho$ — i.e., for **every** vertex of $\gamma$!
- **Proof of (d):**
  - If every $v \in Z_{\min}$ lies on a shortest $(r, r + 1)$-bridge path, then Parts 2(b)–(c) give $(\alpha_1)_u \le k_{\max} - 1$ for every $u \in Z_{\min} \cup N_{\mathcal{B}}(Z_{\min})$. Picking any $v^*$ with $(\alpha_1)_{v^*} = k_{\max}$, its $\operatorname{Aut}(\mathcal{B})$-orbit $\mathcal{O}^*$ is disjoint from the $\operatorname{Aut}(\mathcal{B})$-invariant set $Z_{\min} \cup N_{\mathcal{B}}(Z_{\min})$ (hence at distance $\ge 2$ from $Z_{\min}$), has $|\mathcal{O}^*| \ge k_{\max} + 1 \ge 2$ by Part 1, and is not a twin class by Twin-Orbit Exclusion!
  - Now suppose $\mathcal{B}$ is connected, $\{r, r + 1\}$-bidegreed ($V(\mathcal{B}) = Z_{\min} \sqcup L_{\mathcal{B}}$), and $L_{\mathcal{B}} \subseteq N_{\mathcal{B}}(Z_{\min})$. By Part 2(a), $Z_{\min}$ is independent and $L_{\mathcal{B}} = N_{\mathcal{B}}(Z_{\min}) \ne \varnothing$.
    - If $|Z_{\min}| = 1$, then $Z_{\min} = \{u_0\}$ is a singleton $\operatorname{Aut}(\mathcal{B})$-orbit, so Part 1 forces $(\alpha_1)_{u_0} = 0 < k_{\max}$, while Part 2(b) forces $(\alpha_1)_w < k_{\max}$ for every $w \in N_{\mathcal{B}}(u_0) = L_{\mathcal{B}}$, contradicting $V(\mathcal{B}) = \{u_0\} \sqcup L_{\mathcal{B}}$!
    - If $|Z_{\min}| \ge 2$, because $\mathcal{B}$ is connected with $V(\mathcal{B}) = Z_{\min} \sqcup L_{\mathcal{B}}$, a shortest path between distinct vertices of $Z_{\min}$ has all internal vertices in $L_{\mathcal{B}}$ and is therefore an $(r, r + 1)$-bridge path; hence Part 2(c) applies and forces $\rho(\mathcal{B}) \ge 3$ odd, so no vertex of $L_{\mathcal{B}}$ has two distinct neighbors in $Z_{\min}$. Hence the blocks $B_u := \{u\} \cup N_{\mathcal{B}}(u)$ ($u \in Z_{\min}$) partition $V(\mathcal{B})$ into $|Z_{\min}| \ge 2$ pairwise disjoint sets. For any $v \in Z_{\min}$, connectedness supplies an edge $b_1 b_2 \in E(\mathcal{B})$ with $b_1 \in B_v$ and $b_2 \in B_w$ ($w \in Z_{\min} \setminus \{v\}$); because $N_{\mathcal{B}}(v) \subseteq B_v$, $N_{\mathcal{B}}(w) \subseteq B_w$, and $B_v \cap B_w = \varnothing$, we cannot have $b_1 = v$ or $b_2 = w$, so $b_1 \in N_{\mathcal{B}}(v) \subseteq L_{\mathcal{B}}$ and $b_2 \in N_{\mathcal{B}}(w) \subseteq L_{\mathcal{B}}$, making $(v, b_1, b_2, w)$ a length-$3$ $(r, r + 1)$-bridge path (hence shortest, as $\rho \ge 3$). Thus every $v \in Z_{\min}$ lies on a shortest bridge path, so the first bullet forces $V(\mathcal{B}) \setminus (Z_{\min} \cup N_{\mathcal{B}}(Z_{\min})) \ne \varnothing$, contradicting $V(\mathcal{B}) = Z_{\min} \sqcup L_{\mathcal{B}} = Z_{\min} \cup N_{\mathcal{B}}(Z_{\min})$! Hence $F = 0$. $\square$

---

## 3. Negative-Control Diagnostic Matrix

Theorem 1 supplies a strict negative control separating genuine ERC rigidity theorems from overbroad algebraic claims:

| Polynomial / Regime | $D_\varnothing = \mathcal{U} = 0$? | $S_N$-inv? | Uniform floor $r$? | Common FDS? | Common Joint $(x, y)$? | Occupied FDS Run Length | Orbit Count / Core Class | Verdict / Governing Theorem |
|---|---|---|---|---|---|---|---|---|
| **Thm 1 Mode A ($r \ge 2$)** ($r=2 \Rightarrow N=6{,}328$) | Yes (`(SYS)+(H2)+(MU)+(OFA)+(TD)`) | Yes | Yes ($r \ge 2$) | Yes | **Yes** | $k + 1 = 3r + 4 \ge 10$ (plus isolated $n$) | Huge multi-orbit, variable cores | **Nonzero falsifier** (Thm 1.1) |
| **Thm 1 Mode B (Note, $r \ge 3$)** ($r=3 \Rightarrow N=17{,}204$) | Yes (`(SYS)+(H2)+(MU)+(OFA)+(TD)`) | Yes | Yes ($r \ge 3$) | Yes | **Yes** | $k + 1 = 3r + 4 \ge 13$ (plus isolated $n$) | Huge multi-orbit, variable cores | **Nonzero falsifier** (Thm 1.2) |
| **$L_h$ ($N = 4, \mathbf{D} = (0^1, 1^3)$)** | Yes | **No** ($\dim = 3$) | $r = 0$ | Yes | Yes | $2$ ($D_* = 0$) | Not $S_4$-invariant | **Nonzero boundary witness** (Thm 2.3) |
| **Single-step-run FDS ($D_* \ge 1$ + isolated $\mathbf{M}$)** | Yes | Not needed | Automatic on $Z_*$ | Yes | Not needed | **$\le 2$** ($D_* \ge 1$) | Arbitrary | **$F = 0$ unconditionally** (Thm 2.2) |
| **Single-step-run FDS ($D_* = 0$ + isolated $\mathbf{M}$)** | $D_\varnothing = 0$ alone | **Yes** | $r = 0$ | Yes | Not needed | **$\le 2$** ($D_* = 0$) | Arbitrary | **$F = 0$ unconditionally** (Thm 2.3) |
| **Two-orbit Common-FDS (connected dominated $\{r, r+1\}$ core)** | Yes | **Yes** | Yes ($r \ge 1$) | Yes | Automatic (Thm 3.1) | Arbitrary ($\ge 3$ allowed!) | **$\le 2$ orbits** (single core forced) | **$F = 0$ unconditionally** (Thm 3.2(d)) |

Notice how **both** positive theorems survive the negative-control test cleanly: Theorem 2 requires contiguous run length $\le 2$ (violated by Theorem 1's run length $3r + 4 \ge 10$), while Theorem 3 requires $\le 2$ $S_N$-orbits (violated by Theorem 1's astronomical multi-orbit support), and Theorem 1 proves that **neither** $S_N$-invariance, **nor** arbitrarily large floor $r$, **nor** common core-degree multiset, **nor** even common joint $(x, y)$-bidegree multiset can replace those hypotheses.

---

## 4. Exact Computational Verification (`exp52` and `exp53`)

Both companion scripts use 100% pure Python standard library (zero external dependencies) with exact integer (`int`), exact rational (`fractions.Fraction`), and exact prime-field (`MOD = 2^{61} - 1`) arithmetic:

### 4.1. `exp52_feature_determinant_audit.py` — Symbolic Feature-Determinant & Theorem 2 Audit
1. **Full exact $\mathbb{Z}$-polynomial expansion (`k = 1, 2`):** Expanded $P_R(z)$ completely over $\mathbb{Z}[x, y, z]$ for $(k, |C|) \in \{(1, 1), (1, 2), (1, 3), (2, 1), (2, 2)\}$ (up to $8{,}640$ exact $(x, y)$-monomials across $5$ $z$-coefficients at $k = 2, |C| = 2$). On **every** $z$-coefficient separately: verified $D_\varnothing = 0$, $\mathcal{U} = 0$ (including all column $x_j$-terms), $\mathcal{H}_\varnothing = 0$, exact bidegree $(q_0, p_0)$, common joint $(x, y)$-bidegree multiset, `(MU)` at order $q_0 + 1$, and `(OFA)`.
2. **Exact symbolic unitriangular transition identities (`k = 1, 2, 3, 4`):** Built $T_D(s)$ and $T_{\mathcal{U}}(t; \alpha, \beta)$ in exact sparse $\mathbb{Z}[x, Y, s, t, \alpha, \beta]$ for $k = 1, 2, 3, 4$ ($n = 3, 6, 10, 15$; $p_0 = q_0 = 1, 4, 10, 20$), confirming strict upper-unitriangularity ($\det = 1$) and exact entry-by-entry identity $M_R(x + s\mathbf{1}, Y) = M_R(x, Y) T_D(s)$ and $M_R(x, Y + t(\alpha x + \beta)) = M_R(x, Y) T_{\mathcal{U}}(t; \alpha, \beta)$.
3. **Independent exact $\mathbb{Q}$ Jacobi-derivative & Vandermonde $z$-extraction (`k = 1, 2, 3, 4`):** At non-degenerate rational specializations ($|C| = 3, 5$), verified $\det M_R \ne 0$, exact vanishing $0/1$ of $D_\varnothing, \mathcal{U}, \mathcal{H}_\varnothing$ via Jacobi's trace identity, exact invariance under finite flows $x \mapsto x + s\mathbf{1}$ and $y \mapsto y + t Ax$, and exact Vandermonde extraction showing all $p_0 + 1 \in \{2, 5, 11, 21\}$ bivariate $z$-coefficients are individually nonzero and separately annihilated.
4. **Exact linear-algebra verification of Theorem 2 (13 regimes):** Confirmed `D=(0^1,1^3)` ($N=4, q=p=1$: 12 monomials, labeled nullity $3$, $S_4$-invariant nullity $0$), `D=(0^1,1^2,3^2)` ($N=5, q=2, p=3$: 300 monomials, labeled & $S_5$-inv nullity $0$), `D=(0^1,1^3,3^2)` ($N=6, q=1, p=4$: 1,260 monomials, labeled & $S_6$-inv nullity $0$), and labeled nullity **$0$** on all 10 positive-floor single-step-run / anchor-augmented / non-consecutive regimes including `D=(1^2,2^4)` (3,780 monomials), `D=(1^1,2^5)` (3,240 monomials), `D=(1^2,2^2,4^1)` (1,080 monomials), and `D=(2^2,3^3)` (1,290 monomials).

### 4.2. `exp53_symmetrization_certificate.py` — Bug Exposure & 6-Point Symmetrization Certificate
1. **Part A (Reproducing Catches #1 and #2 at $r = 3, n = 91, g = 187$):** Confirmed offset $s = 2$ has only $1$ recipient row ($j = 2$), that earlier permitted untagged set $\{2, 4, \dots, 26\}$ leaves $0$ tagged recipients at $s = 2$, that the fixed untagged set $\{3, 5, \dots, 27\}$ yields $\ge 1$ tagged recipient across all $1 \le s \le 93$, that the undirected tagged-block adjacency graph is $K_{187}$ ($\operatorname{Aut} = S_{187}$), that the weighted undirected tagged-block graph has automorphism group $D_{187}$ preserving $\tau(i) = -i \pmod{187}$, and that under reversal at $r = 3$, **only** $j = 2$ is palindromic while all $90$ indices $3 \le j \le 92$ are strictly chiral (0 collisions).
2. **Part B (Complete 6-point combinatorial certificates):**

| Family | $r$ | $k$ | $n$ | $g$ | $N = g(n+1)$ | $p = q = gn(r+1)$ | $r+k < n$ | $w(s{=}1) > \max_{s\ge 2}$ | $v_2 \to T_1 > r$ | Unique Codes | $\operatorname{sgn}([M]F)$, $\log_{10}\|[M]F\|$ | Full-Graph Recovery |
|---|---:|---:|---:|---:|---:|---:|---|---|---|---:|---|---|
| **Mode A (2-source)** | **2** | 9 | 55 | 113 | **6,328** | **18,645** | $11 < 55$ | $45 > 1$ | $8 > 2$ | 6,215 / 6,215 | $-1$, $6{,}875.8$ | **All 6,328 vertices verified** |
| Mode A (2-source) | 3 | 12 | 91 | 185 | 17,020 | 67,340 | $15 < 91$ | $156 > 1$ | $11 > 3$ | 16,835 / 16,835 | $+1$, $27{,}273.4$ | Certified |
| Mode A (2-source) | 4 | 15 | 136 | 275 | 37,675 | 187,000 | $19 < 136$ | $360 > 1$ | $14 > 4$ | 37,400 / 37,400 | $-1$, $77{,}291.9$ | Certified |
| Mode A (2-source) | 5 | 18 | 190 | 383 | 73,153 | 436,620 | $23 < 190$ | $684 > 1$ | $17 > 5$ | 72,770 / 72,770 | $+1$, $180{,}232.1$ | Certified |
| **Mode B (earlier 3-source)** | **3** | 12 | 91 | 187 | **17,204** | **68,068** | $15 < 91$ | $78 > 2$ | $11 > 3$ | 17,017 / 17,017 | $+1$, $31{,}283.5$ | **All 17,204 vertices verified** |
| Mode B (earlier 3-source) | 4 | 15 | 136 | 277 | 37,949 | 188,360 | $19 < 136$ | $240 > 2$ | $14 > 4$ | 37,672 / 37,672 | $-1$, $90{,}289.9$ | Certified |
| Mode B (earlier 3-source) | 5 | 18 | 190 | 385 | 73,535 | 438,900 | $23 < 190$ | $513 > 2$ | $17 > 5$ | 73,150 / 73,150 | $+1$, $216{,}548.2$ | Certified |
| Mode B (earlier 3-source) | 6 | 21 | 253 | 511 | 129,794 | 904,981 | $27 < 253$ | $924 > 2$ | $20 > 6$ | 129,283 / 129,283 | $-1$, $449{,}630.2$ | Certified |
