# Universal Max-Load Isolation, Bridge-Path Load Exclusion, Common Full-Degree-Multiset Decoupling, and Exact $N = 4$ Sharpness in Box 2A

Research note · 18 December 2026 · Five completely computer-free structural theorems developed from Design Note (Round 5) Priority 5 (`ASTRA63_ROUND5_RESPONSE.md` §VIII, §X, §XIII Priority 5) and built directly on the independently refereed (`SOUND`) papers `ZERO_FLOOR_AND_D1_MULTIGRAPH_ERC.md` and `OVERLAPPING_FACE_ANNIHILATION_ERC.md`.

*(Companion empirical falsification and switching-digraph report: `TWO_ORBIT_CORE_RIGIDITY_REPORT.md`, `exp43_two_orbit_core_rigidity.py`, `exp44_core_switching_digraph.py`.)*

---

## 1. Setup and Main Theorems

Let $Z_0$ be a finite site set of size $N := |Z_0| \ge 2$, and fix $d \ge 1$. Consider polynomials
$$
\Phi(a, b) \in \mathbb{R}\!\left[a_A : A \in \binom{Z_0}{d},\; b_B : B \in \binom{Z_0}{d+1}\right]
$$
written in monomial form $\Phi(a, b) = \sum_{(\alpha, \beta)} c(\alpha, \beta)\, a^\alpha b^\beta$ (where $\alpha$ is a multiset of $d$-subsets of $Z_0$ with multiplicities $m_\alpha(A)$, $\beta$ is a multiset of $(d+1)$-subsets of $Z_0$ with multiplicities $m_\beta(B)$, $a^\alpha := \prod_A a_A^{m_\alpha(A)}$, and $b^\beta := \prod_B b_B^{m_\beta(B)}$). Let $d_\beta(h) := \sum_{B \ni h} m_\beta(B)$ be the core ($b$-)degree of site $h \in Z_0$. Define the mixed-cut operator
$$
E := \sum_{B \in \binom{Z_0}{d+1}} \left(\sum_{h \in B} a_{B \setminus \{h\}}\right) \partial_{b_B} = \sum_{A \in \binom{Z_0}{d}} a_A \, \mathcal{D}_A, \qquad \mathcal{D}_A := \sum_{j \in Z_0 \setminus A} \partial_{b_{A \cup \{j\}}}.
$$
When $d = 1$, write $x_i := a_{\{i\}}$, $y_{\{u, v\}} := b_{\{u, v\}}$, $\alpha_i := m_\alpha(\{i\})$, $\mathcal{U} := E = \sum_{\{u, v\} \in \binom{Z_0}{2}} (x_u + x_v) \partial_{y_{\{u, v\}}} = \sum_{i \in Z_0} x_i D_i$ (with $D_i := \mathcal{D}_{\{i\}} = \sum_{j \ne i} \partial_{y_{\{i, j\}}}$), $D_\varnothing := \sum_{i \in Z_0} \partial_{x_i}$, and $D_{\mathcal{B}} := \frac{1}{2}[D_\varnothing, \mathcal{U}] = \sum_{\{u, v\} \in \binom{Z_0}{2}} \partial_{y_{\{u, v\}}}$.

Say that $r_h \in \mathbb{Z}_{\ge 0}$ is a **support-wide $b$-degree floor** at $h \in Z_0$ if every $(\alpha, \beta) \in \operatorname{supp}(\Phi)$ satisfies $d_\beta(h) \ge r_h$.

---

### Theorem 1 (Universal Max-Multiplicity Face Exclusion — All $d \ge 1$, Strengthening earlier eq. (42))
Let $\Phi(a, b) \ne 0$ satisfy $E \Phi = 0$, and let $r_j \in \mathbb{Z}_{\ge 0}$ ($j \in Z_0$) be support-wide $b$-degree floors across $Z_0$. *(No $D_R \Phi = 0$, no $S_N$-invariance, no fixed core, no common degree multiset, and no two-orbit hypothesis is assumed.)*
1. **(Max-Multiplicity Star-Down)** For every $A \in \binom{Z_0}{d}$, put $M_A := \max_{(\alpha, \beta) \in \operatorname{supp}(\Phi)} m_\alpha(A) \ge 0$. Then for every $\alpha$ attaining $m_\alpha(A) = M_A$, the coefficient polynomial $F_\alpha(b) := [a^\alpha]\Phi(a, b)$ satisfies
   $$
   \mathcal{D}_A F_\alpha(b) = 0. \tag{1}
   $$
2. **(Max-Load Isolation from Floor Sites)** Consequently, for every $(\alpha, \beta) \in \operatorname{supp}(\Phi)$ attaining $m_\alpha(A) = M_A$ and every $j \in Z_0 \setminus A$ satisfying $d_\beta(j) = r_j$,
   $$
   m_\beta(A \cup \{j\}) = 0. \tag{2}
   $$
   In particular, at $d = 1$, if $\Phi$ is **multiaffine in the original load variables** ($M_{\{i\}} \le 1$ for all $i \in Z_0$), then for every $(\alpha, \beta) \in \operatorname{supp}(\Phi)$, **no loaded site ($\alpha_i = 1$) is adjacent in $\beta$ to any floor site ($d_\beta(j) = r_j$)** — establishing earlier eq. (42) without requiring a common core degree multiset.

---

### Theorem 2 (Unconditional $Z_{\min}$-Independence from $\mathcal{U} F = 0$ Alone — $d = 1$, Variable Core)
At $d = 1$, let $F(x, y) \in \mathbb{R}[x_i, y_{\{u, v\}}]$ satisfy $\mathcal{U} F = 0$, with support-wide $y$-degree floors $d_\beta(h) \ge r_h$ for all $h \in Z_0$. *(No $D_\varnothing F = 0$, no $D_{\mathcal{B}} F = 0$, no $S_N$-invariance, no fixed core, and no two-orbit hypothesis is assumed.)* Then **no** monomial $x^\alpha y^\beta \in \operatorname{supp}(F)$ contains an edge $\{i, j\}$ ($i \ne j$) with $d_\beta(i) = r_i$ and $d_\beta(j) = r_j$.

---

### Theorem 3 ($d = 1$ Pure Bipartite Box 2A: Bridge-Path Max-Load Exclusion & Closure of Dominated Bidegreed Cores — All $r \ge 3$, All $q \ge 1$)
Let $G$ be a finite simple isolate-free graph with $m = |E(G)| \ge 4$ in the **$d = 1$ pure bipartite Box 2A regime** ($\delta(G) = 1$, $M = V_1(G) \ne \varnothing$, $q := |M| \ge 1$, $L = V_2(G)$, $Z = V_{\ge 3}(G)$ independent, $E(M, L) = \varnothing$, core $C = G - M$ having multigraph $\mathcal{B} = \mathcal{B}(\beta_G)$ on $Z$ with minimum degree $r := \min_{h \in Z} d_{\mathcal{B}}(h) \ge 3$, $Z_{\min} := \{h \in Z : d_{\mathcal{B}}(h) = r\}$, $L_{\mathcal{B}} := \{h \in Z : d_{\mathcal{B}}(h) = r + 1\}$, attachment loads $a_G(h) := |N_G(h) \cap M|$). Suppose $G$ admits a nonisomorphic edge-deck rival $H$, and put $k_{\max} := \max_{h \in Z} a_G(h) \ge 1$. Then:
1. **(Max-Load Isolation)** No site $i \in Z$ attaining $a_G(i) = k_{\max}$ is adjacent in $\mathcal{B}$ to any vertex of $Z_{\min}$.
2. **(Bridge-Path Max-Load Exclusion)** Every vertex $u$ lying on any shortest $(r, r + 1)$-bridge path $\gamma = (u_0, u_1, \dots, u_\rho)$ in $\mathcal{B}$ (of global minimum bridge-path length $\rho := \rho(\mathcal{B})$, with $u_0, u_\rho \in Z_{\min}$ and $u_1, \dots, u_{\rho-1} \in L_{\mathcal{B}}$) satisfies $a_G(u) \le k_{\max} - 1$.
3. **(Unconditional Closure of Dominated $\{r, r + 1\}$-Bidegreed Cores)**
   - If every vertex of $Z_{\min}$ lies on a shortest $(r, r + 1)$-bridge path of $\mathcal{B}$, then $\mathcal{B}$ contains an entire $\operatorname{Aut}(\mathcal{B})$-orbit $\mathcal{O}$ of size $|\mathcal{O}| \ge k_{\max} + 1 \ge 2$ disjoint from $Z_{\min} \cup N_{\mathcal{B}}(Z_{\min})$ (i.e. at distance $\ge 2$ from $Z_{\min}$).
   - In particular, **every** $d = 1$ pure bipartite Box 2A graph whose core $\mathcal{B}$ is connected, $\{r, r + 1\}$-bidegreed, and satisfies $L_{\mathcal{B}} \subseteq N_{\mathcal{B}}(Z_{\min})$ (equivalently $P := L_{\mathcal{B}} \setminus N_{\mathcal{B}}(Z_{\min}) = \varnothing$) is **unconditionally edge-reconstructible** for all $r \ge 3$ and all $q \ge 1$.

---

### Theorem 4 (Common Full-Degree-Multiset Slice Decoupling — $d = 1$, Variable Core)
At $d = 1$, let $F(x, y) \ne 0$ be homogeneous of bidegree $(q, p)$ ($q \ge 1$) and supported entirely on monomials sharing a **common full degree multiset** $\mathbf{D}$ (i.e. $\operatorname{sort}(d_\beta(h) + \alpha_h : h \in Z_0) = \mathbf{D}$ for every $(\alpha, \beta) \in \operatorname{supp}(F)$). Put $D_1 := \min \mathbf{D}$, and decompose $F = \sum_{\Delta \in S_{Z_0} \cdot \mathbf{D}} F_\Delta(x, y)$ by labeled full-degree vector $\Delta = (\Delta_h)_{h \in Z_0}$. Then:
1. If $\mathcal{U} F = 0$, then for every $\Delta \in S_{Z_0} \cdot \mathbf{D}$ and every $j \in Z_0$ with $\Delta_j = D_1$,
   $$
   \mathcal{U}_j F_\Delta = 0, \qquad \mathcal{U}_j := \sum_{u \in Z_0 \setminus \{j\}} x_u \partial_{y_{\{u, j\}}}. \tag{3}
   $$
   In particular, fixing $\alpha_j$ and all exterior edges $\beta_{\bar{j}}$ not incident to $j$ fixes $c_u := \alpha_u + m_\beta(uj) = \Delta_u - d_{\beta_{\bar{j}}}(u)$ for each $u \ne j$, reducing (3) to the harmonic star equation $\sum_{u \ne j} \partial_{t_u} P(t) = 0$ of degree $D_1 - \alpha_j$.
2. If $D_\varnothing F = 0$, then for every $\Delta \in S_{Z_0} \cdot \mathbf{D}$ and every $j \in Z_0$ with $\Delta_j = D_1$,
   $$
   \partial_{x_j} F_\Delta = 0 \qquad (\text{i.e. } \alpha_j = 0 \text{ and } d_\beta(j) = D_1). \tag{4}
   $$
   In particular, **no regular full degree multiset** $\mathbf{D} = (k, \dots, k)$ can support a nonzero solution of $D_\varnothing F = 0$ for any $q \ge 1$. Moreover, if some monomial of $F_\Delta$ has $\alpha_u \ge 1$, then $\Delta_u - 1$ occurs in $\mathbf{D}$.
3. If both $\mathcal{U} F = 0$ and $D_\varnothing F = 0$ (hence $D_{\mathcal{B}} F = 0$), then for every $\Delta \in S_{Z_0} \cdot \mathbf{D}$ and every pair of distinct sites $j_1, j_2 \in Z_0$ with $\Delta_{j_1} = \Delta_{j_2} = D_1$,
   $$
   \partial_{y_{\{j_1, j_2\}}} F_\Delta = 0 \tag{5}
   $$
   (sites of minimum full degree are independent in every core $\beta \in \operatorname{supp}(F)$, even with core floor $r = 0$).

---

### Theorem 5 (Exact $N = 4$ Sharpness of earlier eq. (35) & Fixed-Load Lifting Obstruction of $Q_1$)
Take $N = 4$, $d = 1$, $Z_0 = \{0, 1, 2, 3\}$.
1. **(Exact Sharpness of $q \ge 4r$ for all $r \ge 1$)** For each $h \in Z_0$, choose $(i, j, k)$ so that $(h, i, j, k)$ is an even permutation of $(0, 1, 2, 3)$, and define
   $$
   M_h(x, y) := (x_j - x_k) y_{\{h, i\}} + (x_k - x_i) y_{\{h, j\}} + (x_i - x_j) y_{\{h, k\}}, \qquad F_{4, 1}(x, y) := \prod_{h=0}^3 M_h(x, y).
   $$
   Then for every integer $r \ge 1$, $F_{4, 1}^r$ is a **nonzero, $S_4$-invariant** polynomial of bidegree $(q = 4r, p = 4r)$ satisfying $\mathcal{U}(F_{4, 1}^r) = 0$, $D_\varnothing(F_{4, 1}^r) = 0$, and support-wide core floor $d_\beta(h) \ge r$ at all four sites. Thus earlier four-site bound $q \ge 4r$ (Round 5 eq. (35)) is **exact for every $r \ge 1$**.
2. **(Impossibility of Two-Orbit Fixed-Load Lifting of $Q_1$)** Set $u_1 := y_{01}y_{23}$, $u_2 := y_{02}y_{13}$, $u_3 := y_{03}y_{12}$, $s_1 := y_{01}+y_{23}$, $s_2 := y_{02}+y_{13}$, $s_3 := y_{03}+y_{12}$, and
   $$
   Q_1(y) := u_1(s_2 - s_3) + u_2(s_3 - s_1) + u_3(s_1 - s_2).
   $$
   Then $Q_1$ is a nonzero solution of the $b$-only system $D_{\mathcal{B}} Q_1 = 0$ and $D_{h_1} D_{h_2} D_{h_3} Q_1 = 0$ ($p = 3, r = 1, q = 2$) supported on all $12$ labeled copies of $P_4$ with coefficients $\pm 1$, transforming in the sign representation $\pi \cdot Q_1 = \operatorname{sgn}(\pi) Q_1$ of $S_4$. Consequently, for **any** fixed load vector $\alpha_0 \in \mathbb{Z}_{\ge 0}^4$:
   - if $\alpha_0$ has a repeated entry, every full-graph $S_4$-orbit in $\{(\alpha_0, \beta) : \beta \in \operatorname{supp}(Q_1)\}$ receives both $+1$ and $-1$ signs (contradicting isomorphism invariance of $f$);
   - if $\alpha_0$ has four pairwise distinct entries, the $12$ terms of $Q_1$ realize **$12$ pairwise nonisomorphic** unrooted full-graph types $(\alpha_0, P_4) \bmod S_4$.

   In particular, $Q_1$ cannot lift (as a fixed-load slice at any $\alpha_0$) to an isomorphism-invariant two-orbit full-graph rival.

---

## 2. Proofs

### Step 1. Proof of Theorem 1 (Universal Max-Multiplicity Face Exclusion)

Write $\Phi(a, b) = \sum_\alpha a^\alpha F_\alpha(b)$, where $F_\alpha(b) = [a^\alpha]\Phi(a, b) \in \mathbb{R}[b]$. Since $E = \sum_{A' \in \binom{Z_0}{d}} a_{A'} \mathcal{D}_{A'}$, the equation $E \Phi = 0$ expands as
$$
0 = E \Phi = \sum_{\alpha'} \sum_{A' \in \binom{Z_0}{d}} a^{\alpha' + \{A'\}} \, \mathcal{D}_{A'} F_{\alpha'}(b).
$$
1. Fix $A \in \binom{Z_0}{d}$ and any multiset $\alpha$ with $m_\alpha(A) = M_A := \max_{(\tilde{\alpha}, \tilde{\beta}) \in \operatorname{supp}(\Phi)} m_{\tilde{\alpha}}(A)$ (note this holds equally if $M_A = 0$). Extract the coefficient of $a^{\alpha + \{A\}}$ in $E \Phi = 0$. A pair $(\alpha', A')$ satisfies $\alpha' + \{A'\} = \alpha + \{A\}$ if and only if either:
   - $A' = A$ and $\alpha' = \alpha$; or
   - $A' \ne A$, in which case $m_{\alpha'}(A) = m_{\alpha + \{A\}}(A) = M_A + 1 > M_A$, forcing $F_{\alpha'} = 0$ by definition of $M_A$.

   Therefore $0 = [a^{\alpha + \{A\}}](E \Phi) = \mathcal{D}_A F_\alpha(b)$, proving (1).

2. Suppose for contradiction that $(\alpha, \beta) \in \operatorname{supp}(\Phi)$ satisfies $m_\alpha(A) = M_A$, $j \in Z_0 \setminus A$ satisfies $d_\beta(j) = r_j$, and $m_\beta(A \cup \{j\}) \ge 1$. Put $\beta' := \beta - \{A \cup \{j\}\}$, so $d_{\beta'}(j) = d_\beta(j) - 1 = r_j - 1$. Extracting $[b^{\beta'}]$ from (1) gives
   $$
   0 = [b^{\beta'}]\!\left(\sum_{k \in Z_0 \setminus A} \partial_{b_{A \cup \{k\}}} F_\alpha\right) = \sum_{k \in Z_0 \setminus A} \big(m_{\beta'}(A \cup \{k\}) + 1\big) \, [b^{\beta' + \{A \cup \{k\}\}}] F_\alpha.
   $$
   Because $j \notin A$, for every $k \in Z_0 \setminus (A \cup \{j\})$ we have $j \notin A \cup \{k\}$, so the multiset $\tilde{\beta}_k := \beta' + \{A \cup \{k\}\}$ has $d_{\tilde{\beta}_k}(j) = d_{\beta'}(j) = r_j - 1 < r_j$. By the support-wide $b$-degree floor $r_j$ at $j$, $[b^{\tilde{\beta}_k}] F_\alpha = [a^\alpha b^{\tilde{\beta}_k}]\Phi = 0$ for every $k \ne j$. Only $k = j$ remains, yielding
   $$
   0 = m_\beta(A \cup \{j\}) \, [b^\beta] F_\alpha,
   $$
   contradicting $m_\beta(A \cup \{j\}) \ge 1$ and $[b^\beta] F_\alpha = c(\alpha, \beta) \ne 0$. Hence $m_\beta(A \cup \{j\}) = 0$, proving (2).

   When $d = 1$ and $\Phi$ is multiaffine in $x_i = a_{\{i\}}$ ($M_{\{i\}} \le 1$ for all $i$), any $(\alpha, \beta) \in \operatorname{supp}(\Phi)$ with $\alpha_i \ge 1$ forces $M_{\{i\}} \ge 1$ and hence $\alpha_i = 1 = M_{\{i\}}$, so (2) gives $m_\beta(\{i, j\}) = 0$ for every $j \ne i$ with $d_\beta(j) = r_j$. $\square$

---

### Step 2. Proof of Theorem 2 (Unconditional $Z_{\min}$-Independence from $\mathcal{U} F = 0$ Alone)

Suppose for contradiction that some $(\alpha, \beta) \in \operatorname{supp}(F)$ has $m_\beta(\{i, j\}) \ge 1$ ($i \ne j$) with $d_\beta(i) = r_i$ and $d_\beta(j) = r_j$. Fix this $\beta$. Since $F$ is a finite polynomial and $(\alpha, \beta) \in \operatorname{supp}(F)$, the set $\{\tilde{\alpha} \in \mathbb{Z}_{\ge 0}^{Z_0} : (\tilde{\alpha}, \beta) \in \operatorname{supp}(F)\}$ is nonempty; choose $\tilde{\alpha}$ in this set **minimizing $\tilde{\alpha}_j \ge 0$**.

Put $\beta' := \beta - \{\{i, j\}\}$, so $d_{\beta'}(i) = r_i - 1$ and $d_{\beta'}(j) = r_j - 1$. Writing $\mathcal{U} = \sum_{u \in Z_0} \sum_{v \in Z_0 \setminus \{u\}} x_u \partial_{y_{\{u, v\}}}$ and extracting $[x^{\tilde{\alpha} + e_i} y^{\beta'}](\mathcal{U} F) = 0$ gives
$$
0 = \sum_{\substack{u \in Z_0 \\ (\tilde{\alpha} + e_i)_u \ge 1}} \sum_{v \in Z_0 \setminus \{u\}} \big(m_{\beta'}(\{u, v\}) + 1\big) \, c\big(\tilde{\alpha} + e_i - e_u,\; \beta' + \{\{u, v\}\}\big).
$$
For any summand $(u, v)$ to be nonzero, the multigraph $\beta' + \{\{u, v\}\}$ must satisfy both $d_{\beta' + \{\{u, v\}\}}(i) \ge r_i$ and $d_{\beta' + \{\{u, v\}\}}(j) \ge r_j$. Because adding the single edge $\{u, v\}$ increases the degrees of $u$ and $v$ by $1$ and leaves all other degrees unchanged, we must have $\{u, v\} = \{i, j\}$, hence $\beta' + \{\{u, v\}\} = \beta$. Thus at most two ordered pairs $(u, v)$ can contribute:
- $(u, v) = (i, j)$ (always valid since $(\tilde{\alpha} + e_i)_i = \tilde{\alpha}_i + 1 \ge 1$), giving $m_\beta(\{i, j\}) \, c(\tilde{\alpha}, \beta)$;
- $(u, v) = (j, i)$ (present only if $\tilde{\alpha}_j \ge 1$), giving $m_\beta(\{i, j\}) \, c(\tilde{\alpha} + e_i - e_j, \beta)$.

In the second case, $(\tilde{\alpha} + e_i - e_j)_j = \tilde{\alpha}_j - 1 < \tilde{\alpha}_j$, so $c(\tilde{\alpha} + e_i - e_j, \beta) = 0$ by minimality of $\tilde{\alpha}_j$. Therefore $0 = m_\beta(\{i, j\}) \, c(\tilde{\alpha}, \beta)$, contradicting $m_\beta(\{i, j\}) \ge 1$ and $c(\tilde{\alpha}, \beta) \ne 0$. $\square$

---

### Step 3. Proof of Theorem 3 ($d = 1$ Pure Bipartite Box 2A Bridge-Path Exclusion & Dominated Bidegreed Closure)

Assume $G$ lies in the $d = 1$ pure bipartite Box 2A regime ($r \ge 3$) and admits a nonisomorphic edge-deck rival $H$. By `OVERLAPPING_FACE_ANNIHILATION_ERC.md` Corollary 3.1, $q \ge r + 1 \ge 4$, so $t = d q = q \ge 2$. By `ZERO_FLOOR_AND_D1_MULTIGRAPH_ERC.md` Theorem 1.1, $C_H \cong C_G = C$ (hence $\mathcal{B}_H \cong \mathcal{B}_G = \mathcal{B}$), and for every $\operatorname{Aut}(C)$-orbit $\mathcal{O} \subseteq Z$ — which coincides with an $\operatorname{Aut}(\mathcal{B})$-orbit on $Z$, since $r \ge 3$ separates $L = V_2(C)$ from $Z = V_{\ge 3}(C)$ by degree and restriction $\operatorname{Aut}(C) \to \operatorname{Aut}(\mathcal{B})$ is surjective via arbitrary bijections on the degree-$2$ fibers $L_{\{u, v\}}$ — the orbit-load histogram $h_{\mathcal{O}}(k)$ is identical in $G$ and $H$ with contiguous support $\{0, 1, \dots, k_{\max}(\mathcal{O})\}$. In particular, $\max_{h \in Z} a_H(h) = \max_{h \in Z} a_G(h) =: k_{\max} \ge 1$ (since $\sum_{h \in Z} a_G(h) = q \ge 4$).

Fix a labeled copy of $G$ on $V = M_0 \sqcup L_0 \sqcup Z_0$ with load vector $\alpha_G$ and core multigraph $\beta_G$ ($\mathcal{B} = \mathcal{B}(\beta_G)$), and let $\Phi(a, b)$ be the factorial-normalized rival polynomial of `ZERO_FLOOR_AND_D1_MULTIGRAPH_ERC.md` Theorem 2. Then $\Phi \ne 0$ satisfies $E \Phi = 0$, every $(\alpha, \beta) \in \operatorname{supp}(\Phi)$ satisfies $\mathcal{B}(\beta) \cong \mathcal{B}$ (giving the uniform support-wide $b$-degree floor $r_h = r$ for every $h \in Z_0$), and $\Phi$ is $S_{Z_0}$-invariant (since $X_{\pi \cdot \alpha, \pi \cdot \beta} \cong X_{\alpha, \beta}$ for all $\pi \in S_{Z_0}$). By $S_{Z_0}$-invariance and $\max a_G = \max a_H = k_{\max}$, we have
$$
M_{\{i\}} := \max_{(\alpha, \beta) \in \operatorname{supp}(\Phi)} \alpha_i = k_{\max} \qquad \forall\, i \in Z_0.
$$

1. **Proof of Part 1 (Max-Load Isolation):** For any $i \in Z_0$ with $a_G(i) = k_{\max} = M_{\{i\}}$ and any $j \in Z_{\min}(\mathcal{B}) \setminus \{i\}$ ($d_{\beta_G}(j) = r$), applying Theorem 1 Part 2 to $(\alpha_G, \beta_G) \in \operatorname{supp}(\Phi)$ with $A = \{i\}$ immediately yields $m_{\beta_G}(\{i, j\}) = 0$.

2. **Proof of Part 2 (Bridge-Path Max-Load Exclusion):** Let $\gamma = (u_0, u_1, \dots, u_\rho)$ be any shortest $(r, r + 1)$-bridge path in $\mathcal{B}$ ($u_0, u_\rho \in Z_{\min}$, $u_1, \dots, u_{\rho-1} \in L_{\mathcal{B}}$, $\rho \ge 3$ odd by `ZERO_FLOOR_AND_D1_MULTIGRAPH_ERC.md` Theorem 3.1). By `ZERO_FLOOR_AND_D1_MULTIGRAPH_ERC.md` Step 3.1, the $\rho + 1$ rotated multigraphs $\mathcal{B}_0, \mathcal{B}_1, \dots, \mathcal{B}_\rho$ on $Z_0$ satisfy, for every $k \in \{0, 1, \dots, \rho\}$ (indices modulo $\rho + 1$):
   - $f(X_{\alpha_G, \mathcal{B}_k}) = (-1)^k f(G) \ne 0$, hence $(\alpha_G, \mathcal{B}_k) \in \operatorname{supp}(\Phi)$ with the **same** load vector $\alpha_G$;
   - $u_k \in Z_{\min}(\mathcal{B}_k)$ (i.e. $d_{\mathcal{B}_k}(u_k) = r$);
   - $m_{\mathcal{B}_k}(\{u_k, u_{k+1}\}) = 1$.

   Applying Theorem 1 Part 2 to $(\alpha_G, \mathcal{B}_k) \in \operatorname{supp}(\Phi)$ with $j = u_k \in Z_{\min}(\mathcal{B}_k)$ and $A = \{u_{k+1}\}$ shows that $\alpha_G(u_{k+1}) \ne M_{\{u_{k+1}\}} = k_{\max}$, hence $a_G(u_{k+1}) \le k_{\max} - 1$. As $k$ ranges over $\{0, 1, \dots, \rho\}$, $u_{k+1} \pmod{\rho + 1}$ traverses every vertex $u_0, u_1, \dots, u_\rho$ of $\gamma$.

3. **Proof of Part 3 (Orbit Wall & Dominated Bidegreed Closure):**
   - If every $v \in Z_{\min}$ lies on a shortest $(r, r + 1)$-bridge path of $\mathcal{B}$, then Part 2 gives $a_G(v) < k_{\max}$ for all $v \in Z_{\min}$, and Part 1 gives $a_G(b) < k_{\max}$ for all $b \in N_{\mathcal{B}}(Z_{\min})$. Choose any vertex $v^* \in Z$ attaining $a_G(v^*) = k_{\max}$; then $v^* \notin Z_{\min} \cup N_{\mathcal{B}}(Z_{\min})$. Because $Z_{\min} \cup N_{\mathcal{B}}(Z_{\min})$ is invariant under $\operatorname{Aut}(\mathcal{B})$, the entire $\operatorname{Aut}(\mathcal{B})$-orbit $\mathcal{O}$ of $v^*$ is disjoint from $Z_{\min} \cup N_{\mathcal{B}}(Z_{\min})$ (distance $\ge 2$ from $Z_{\min}$). By orbit-load contiguity (`ZERO_FLOOR_AND_D1_MULTIGRAPH_ERC.md` Theorem 1.1), $\mathcal{O}$ contains vertices of loads $0, 1, \dots, k_{\max}$, so $|\mathcal{O}| \ge k_{\max} + 1 \ge 2$.
   - Now assume $\mathcal{B}$ is connected, $\{r, r + 1\}$-bidegreed, and $L_{\mathcal{B}} \subseteq N_{\mathcal{B}}(Z_{\min})$. By `ZERO_FLOOR_AND_D1_MULTIGRAPH_ERC.md` Theorems 2.2, 3.1, and 3.2: $Z_{\min}$ is independent (which immediately upgrades $L_{\mathcal{B}} \subseteq N_{\mathcal{B}}(Z_{\min})$ to $L_{\mathcal{B}} = N_{\mathcal{B}}(Z_{\min})$ and forces $L_{\mathcal{B}} \ne \varnothing$ since $r \ge 3$), $|Z_{\min}| \ge r + 1 \ge 4$, and $\rho(\mathcal{B}) \in \{3, 5, 7, \dots\}$ is odd. Since $\rho(\mathcal{B}) \ge 3$, no vertex of $L_{\mathcal{B}}$ has two distinct neighbors in $Z_{\min}$ (else they form a length-$2$ bridge path). Since $L_{\mathcal{B}} = N_{\mathcal{B}}(Z_{\min})$, the blocks $B_u := \{u\} \cup N_{\mathcal{B}}(u)$ ($u \in Z_{\min}$) partition $V(\mathcal{B})$ into $|Z_{\min}| \ge 4$ pairwise disjoint sets. Fix any $v \in Z_{\min}$. Because $\mathcal{B}$ is connected, there exists an edge $b_1 b_2 \in E(\mathcal{B})$ with $b_1 \in B_v$ and $b_2 \in B_w$ for some $w \in Z_{\min} \setminus \{v\}$. Since $Z_{\min}$ is independent and $N_{\mathcal{B}}(v) \subseteq B_v$, $N_{\mathcal{B}}(w) \subseteq B_w$, we have $b_1 \in N_{\mathcal{B}}(v) \subseteq L_{\mathcal{B}}$ and $b_2 \in N_{\mathcal{B}}(w) \subseteq L_{\mathcal{B}}$. Thus $(v, b_1, b_2, w)$ is a simple $(r, r + 1)$-bridge path of length $3$. Because $\rho(\mathcal{B}) \ge 3$, necessarily $\rho(\mathcal{B}) = 3$, and $(v, b_1, b_2, w)$ is a shortest $(r, r + 1)$-bridge path containing $v$. Therefore every $v \in Z_{\min}$ lies on a shortest $(r, r + 1)$-bridge path, so by the first bullet $V(\mathcal{B}) \setminus (Z_{\min} \cup N_{\mathcal{B}}(Z_{\min}))$ must be nonempty — contradicting $V(\mathcal{B}) = Z_{\min} \sqcup L_{\mathcal{B}} = Z_{\min} \cup N_{\mathcal{B}}(Z_{\min})$. Hence no rival $H$ exists. $\square$

---

### Step 4. Proof of Theorem 4 (Common Full-Degree-Multiset Slice Decoupling)

For each site $h \in Z_0$, let $E_h := x_h \partial_{x_h} + \sum_{k \ne h} y_{\{h, k\}} \partial_{y_{\{h, k\}}}$ be the full-degree Euler operator at $h$. A monomial $x^\alpha y^\beta$ belongs to $F_\Delta$ if and only if $E_h(x^\alpha y^\beta) = \Delta_h (x^\alpha y^\beta)$ for every $h \in Z_0$, and by hypothesis $F_{\Delta'} = 0$ whenever $\Delta' \notin S_{Z_0} \cdot \mathbf{D}$ (in particular whenever $\min_h \Delta'_h < D_1$).

1. **Proof of (3):** Decompose $\mathcal{U} = \sum_{v \in Z_0} \mathcal{U}_v$, where $\mathcal{U}_v := \sum_{u \ne v} x_u \partial_{y_{\{u, v\}}}$. Each term $x_u \partial_{y_{\{u, v\}}}$ preserves $E_h$ for all $h \ne v$ (including $h = u$, where $x_u$ adds $1$ and $\partial_{y_{\{u, v\}}}$ subtracts $1$) and lowers $E_v$ by $1$; hence $\mathcal{U}_v$ maps $F_{\Delta'}$ into full-degree vector $\Delta' - e_v$. Fix $\Delta \in S_{Z_0} \cdot \mathbf{D}$ and $j \in Z_0$ with $\Delta_j = D_1$, and extract the $(\Delta - e_j)$-graded component of $\mathcal{U} F = 0$:
   $$
   0 = [\text{full-deg} = \Delta - e_j](\mathcal{U} F) = \sum_{v \in Z_0} \mathcal{U}_v F_{\Delta - e_j + e_v}.
   $$
   For any $v \ne j$, the vector $\Delta' := \Delta - e_j + e_v$ satisfies $\Delta'_j = D_1 - 1 < D_1$, so $F_{\Delta'} = 0$. Only $v = j$ survives, yielding $\mathcal{U}_j F_\Delta = 0$.

   Fixing $\alpha_j$ and the exterior edges $\beta_{\bar{j}}$ (edges not containing $j$), every monomial of $F_\Delta$ with that exterior part satisfies $\alpha_u + m_\beta(uj) = \Delta_u - d_{\beta_{\bar{j}}}(u) =: c_u$ for every $u \ne j$, and $\sum_{u \ne j} m_\beta(uj) = d_\beta(j) = D_1 - \alpha_j$. Factoring out $x_j^{\alpha_j} y^{\beta_{\bar{j}}} \prod_{u \ne j} x_u^{c_u}$ in the ratio variables $t_u := y_{\{u, j\}} / x_u$ (equivalently via the linear bijection $x_u^{c_u - m_u} y_{\{u, j\}}^{m_u} \leftrightarrow t_u^{m_u}$ on $0 \le m_u \le c_u$) identifies $\mathcal{U}_j = \sum_{u \ne j} x_u \partial_{y_{\{u, j\}}}$ with $\sum_{u \ne j} \partial_{t_u}$ on the homogeneous polynomial $P(t)$ of degree $D_1 - \alpha_j$.

2. **Proof of (4):** Write $D_\varnothing = \sum_{v \in Z_0} \partial_{x_v}$, where $\partial_{x_v}$ maps $F_{\Delta'}$ into full-degree vector $\Delta' - e_v$. Extracting the $(\Delta - e_j)$-graded component of $D_\varnothing F = 0$ (where $\Delta_j = D_1$) gives
   $$
   0 = \sum_{v \in Z_0} \partial_{x_v} F_{\Delta - e_j + e_v} = \partial_{x_j} F_\Delta,
   $$
   since every $v \ne j$ has $(\Delta - e_j + e_v)_j = D_1 - 1 < D_1$. Thus $\alpha_j = 0$ and $d_\beta(j) = \Delta_j - \alpha_j = D_1$. If $\mathbf{D} = (k, \dots, k)$ is regular, every $j \in Z_0$ has $\Delta_j = D_1$, so $\alpha_j = 0$ for all $j$, contradicting $q = \sum_j \alpha_j \ge 1$. Similarly, if some monomial of $F_\Delta$ has $\alpha_u \ge 1$, then $\partial_{x_u} F_\Delta \ne 0$, so in $0 = [\text{full-deg} = \Delta - e_u](D_\varnothing F) = \partial_{x_u} F_\Delta + \sum_{v \ne u} \partial_{x_v} F_{\Delta - e_u + e_v}$ there must exist $v \ne u$ with $\Delta - e_u + e_v \in S_{Z_0} \cdot \mathbf{D}$. Comparing multisets of $\Delta$ and $\Delta - e_u + e_v$ forces $\{\!\{\Delta_u - 1, \Delta_v + 1\}\!\} = \{\!\{\Delta_u, \Delta_v\}\!\}$, hence $\Delta_v = \Delta_u - 1 \in \mathbf{D}$.

3. **Proof of (5):** From $\mathcal{U} F = 0$ and $D_\varnothing F = 0$, we have $2 D_{\mathcal{B}} F = (D_\varnothing \mathcal{U} - \mathcal{U} D_\varnothing) F = 0$, so $D_{\mathcal{B}} F = \sum_{\{a, b\} \in \binom{Z_0}{2}} \partial_{y_{\{a, b\}}} F = 0$. Since $\partial_{y_{\{a, b\}}}$ maps $F_{\Delta'}$ into $\Delta' - e_a - e_b$, extracting the $(\Delta - e_{j_1} - e_{j_2})$-graded component (where $\Delta_{j_1} = \Delta_{j_2} = D_1$ and $j_1 \ne j_2$) yields
   $$
   0 = \sum_{\{a, b\} \in \binom{Z_0}{2}} \partial_{y_{\{a, b\}}} F_{\Delta - e_{j_1} - e_{j_2} + e_a + e_b}.
   $$
   For $\Delta' := \Delta - e_{j_1} - e_{j_2} + e_a + e_b$ to satisfy $\Delta'_{j_1} \ge D_1$ and $\Delta'_{j_2} \ge D_1$, we must have $\{a, b\} = \{j_1, j_2\}$ uniquely, giving $\partial_{y_{\{j_1, j_2\}}} F_\Delta = 0$. $\square$

---

### Step 5. Proof of Theorem 5 (Exact $N = 4$ Sharpness & $Q_1$ Lifting Obstruction)

1. **Proof of Part 1 ($F_{4, 1}^r$):** Fix $h \in \{0, 1, 2, 3\}$ and any even-permutation complement $(i, j, k)$ (note $M_h$ is unchanged by cyclically permuting $(i, j, k)$, so it is well-defined independent of the choice of even permutation). Directly:
   - $D_\varnothing(M_h) = (1 - 1) y_{\{h, i\}} + (1 - 1) y_{\{h, j\}} + (1 - 1) y_{\{h, k\}} = 0$.
   - $\mathcal{U}(M_h) = (x_j - x_k)(x_h + x_i) + (x_k - x_i)(x_h + x_j) + (x_i - x_j)(x_h + x_k) = x_h\big((x_j - x_k) + (x_k - x_i) + (x_i - x_j)\big) + (x_i x_j - x_i x_k + x_j x_k - x_i x_j + x_i x_k - x_j x_k) = 0$.
   - Every monomial of $M_h$ has bidegree $(1, 1)$ and $y$-degree $1$ at $h$.
   - For any $\pi \in S_4$, the quadruple $(\pi(h), \pi(i), \pi(j), \pi(k))$ has parity $\operatorname{sgn}(\pi)$ relative to an even permutation starting with $\pi(h)$, so $\pi \cdot M_h = \operatorname{sgn}(\pi) M_{\pi(h)}$.

   Because $\mathcal{U}$ and $D_\varnothing$ are derivations, $F_{4, 1}^r = \big(\prod_{h=0}^3 M_h\big)^r$ has bidegree $(4r, 4r)$, satisfies $\mathcal{U}(F_{4, 1}^r) = 0$ and $D_\varnothing(F_{4, 1}^r) = 0$, has $y$-degree $\ge r$ at every site $h \in \{0, 1, 2, 3\}$, and satisfies $\pi \cdot F_{4, 1}^r = \operatorname{sgn}(\pi)^{4r} F_{4, 1}^r = F_{4, 1}^r$ for all $\pi \in S_4$. Finally, $F_{4, 1}$ is nonzero: evaluating at $x = (0, 1, 2, 3)$, $y_{01} = y_{23} = 1$, and $y_{02} = y_{03} = y_{12} = y_{13} = 0$ gives $M_0 = x_2 - x_3 = -1$, $M_1 = x_3 - x_2 = +1$, $M_2 = x_0 - x_1 = -1$, $M_3 = x_1 - x_0 = +1$, hence $F_{4, 1}^r = (+1)^r = 1 \ne 0$.

2. **Proof of Part 2 ($Q_1$):** Since $D_{\mathcal{B}}(u_a) = s_a$ and $D_{\mathcal{B}}(s_b - s_c) = 2 - 2 = 0$, we obtain
   $$
   D_{\mathcal{B}}(Q_1) = s_1(s_2 - s_3) + s_2(s_3 - s_1) + s_3(s_1 - s_2) = 0.
   $$
   For every $h \in \{0, 1, 2, 3\}$, $D_h(s_a) = 1$ for all $a \in \{1, 2, 3\}$, so $D_h(s_b - s_c) = 0$, while $D_h(u_a) = y_{e_a(h)}$ where $e_a(h)$ is the edge of matching $a$ **not** containing $h$. Hence by the Leibniz rule $D_h(Q_1)$ is linear in $\{y_e : h \notin e\}$ with coefficients $(s_b - s_c)$ annihilated by every $D_k$. Applying any second $D_{k_1}$ via the Leibniz rule (since $D_{k_1}(s_b - s_c) = 0$) gives a linear combination of $(s_b - s_c)$ (in particular $D_h^2(Q_1) = 0$), and applying any third $D_{k_2}$ annihilates it identically: $D_{k_2} D_{k_1} D_h(Q_1) = 0$ for all $h, k_1, k_2 \in Z_0$.

   Expanding $u_a(s_b - s_c)$ yields $3 \times 4 = 12$ degree-$3$ monomials, each consisting of one perfect matching (the two end edges of a $P_4$) together with one edge of a second matching (the middle edge of that $P_4$). Because every labeled $P_4$ on $\{0, 1, 2, 3\}$ uniquely determines its end-edge matching and middle edge, all $12$ monomials are distinct and cover all $4!/2 = 12$ labeled copies of $P_4$ with coefficients $\pm 1$ (every vertex having degree $\ge 1$, so $r = 1$). Every transposition $\tau \in S_4$ fixes one matching $u_a, s_a$ and swaps the other two $(u_b, s_b) \leftrightarrow (u_c, s_c)$, negating $Q_1$; hence $\pi \cdot Q_1 = \operatorname{sgn}(\pi) Q_1$ for all $\pi \in S_4$.

   Now fix any load vector $\alpha_0 \in \mathbb{Z}_{\ge 0}^4$:
   - If $\alpha_0$ has a repeated entry $(\alpha_0)_a = (\alpha_0)_b$ ($a \ne b$), the transposition $\tau = (a\,b)$ fixes $\alpha_0$ and maps every labeled $P \in \operatorname{supp}(Q_1)$ to $\tau(P) \in \operatorname{supp}(Q_1)$ with $(\alpha_0, \tau(P)) = \tau \cdot (\alpha_0, P)$ lying in the **same** $S_4$-orbit while $[y^{\tau(P)}]Q_1 = -[y^P]Q_1$. Thus every full-graph $S_4$-orbit in $\{(\alpha_0, P)\}$ carries both signs $+1$ and $-1$.
   - If $\alpha_0$ has four pairwise distinct entries, then $\operatorname{Stab}_{S_4}(\alpha_0) = \{\mathrm{id}\}$, so $(\alpha_0, P)$ and $(\alpha_0, P')$ lie in the same $S_4$-orbit if and only if $P = P'$. Thus the $12$ monomials of $Q_1$ generate $12$ distinct unrooted full-graph isomorphism types. $\square$
