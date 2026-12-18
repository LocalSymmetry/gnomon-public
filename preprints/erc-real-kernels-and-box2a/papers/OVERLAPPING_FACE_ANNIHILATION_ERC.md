# Overlapping-Face Annihilation, $q \le r$ Box 2A Closure, and Active-Site Concentration

Research note · 17 December 2026 · Joint mixed-operator and link-operator annihilation in the pure bipartite and frozen partial-pure Box 2A regimes across all $d \ge 1$, developed from earlier (`xhigh`) Round 3 guidance and built directly on the independently refereed (`SOUND`) papers `BOX2A_OPERATOR_CLOSURE.md`, `ZERO_FLOOR_AND_D1_MULTIGRAPH_ERC.md`, and `PARTIAL_PURE_AND_BIDEGREED_ERC.md`.

---

## 1. Setup and Main Theorems

Let $G$ be a finite simple isolate-free graph on $V := V(G)$ with $m = |E(G)| \ge 4$, minimum degree $d = \delta(G) \ge 1$, $M = V_d(G)$, $L = V_{d+1}(G)$, $Z = \{v \in V : d_G(v) \ge d + 2\}$, $C = G - M$, $q = |M|$, $P = \{x \in L : N_G(x) \subseteq Z\}$, $N_L = L \setminus P$, $r := \min_{h \in Z} d_C(h)$, and $Z_{\min} := \{h \in Z : d_C(h) = r\}$.

We work in either of our two established factorial-normalized row-polynomial settings (fixing a labeled copy of $G$ on $V$ with $M_0 := M, P_0 := P, N_0 := N_L, Z_0 := Z$, and letting $H \not\cong G$ be a hypothetical edge-deck rival with signed measure $f$):
- **Pure bipartite Box 2A** (`BOX2A_OPERATOR_CLOSURE.md` Theorem 4 & `ZERO_FLOOR_AND_D1_MULTIGRAPH_ERC.md` Theorem 2): $M, L, Z$ independent, $E(M, L) = \varnothing$, $r \ge d + 2$ (here $N_0 = \varnothing$, $P_0 = L_0$, $G_{\text{np}}$ is edgeless on $Z_0$, and $\Phi := \Phi(a, b)$).
- **Frozen partial-pure Box 2A** (`PARTIAL_PURE_AND_BIDEGREED_ERC.md` Theorem A): $M, Z$ independent, $E(M, L) = \varnothing$, $r \ge d + 3$, arbitrary $G[L]$, with $G_{\text{np}} := G[N_0 \cup Z_0]$ frozen, $\Phi := \Phi_{\text{np}}(a, b)$, and $X_{\alpha, \beta} := X_{\alpha, \beta}^{\text{np}}$.

In both settings, $\Phi(a, b)$ is a nonzero polynomial in variables $\{a_A : A \in \binom{Z_0}{d}\}$ (degree $q$) and $\{b_B : B \in \binom{Z_0}{d+1}\}$ (degree $|P|$) satisfying the two commuting operator families:
$$
\mathcal{D}_{A_1} \cdots \mathcal{D}_{A_{q+1}} \Phi = 0 \qquad \forall\, A_1, \dots, A_{q+1} \in \binom{Z_0}{d}, \tag{MU}
$$
$$
\mathcal{H}_R \Phi = 0 \qquad \forall\, R \in \binom{Z_0}{d - 1}, \tag{H2}
$$
where $\mathcal{D}_A := \sum_{|B| = d+1,\, B \supset A} \partial_{b_B}$ and $\mathcal{H}_R := \sum_{|B| = d+1,\, B \supset R} \partial_{b_B}$ (noting that in `ZERO_FLOOR_AND_D1_MULTIGRAPH_ERC.md` Step 2.1 and `PARTIAL_PURE_AND_BIDEGREED_ERC.md` Proof of Theorem A, $[D_R, E] = 2 \mathcal{H}_R$ gives $\mathcal{H}_R \Phi = 0$ directly on $\Phi$).

For any site $h \in Z_0$, let **$r_h \in \mathbb{Z}_{\ge 0}$** be a **support-wide $b$-degree lower bound** on $\Phi$, meaning every monomial $a^\alpha b^\beta$ occurring with nonzero coefficient in $\Phi$ satisfies $d_\beta(h) := \sum_{B \ni h} m_\beta(B) \ge r_h$. Specifically:
- in **pure bipartite Box 2A**, $r_h = r$ holds for **every** $h \in Z_0$;
- in **frozen partial-pure Box 2A** ($r \ge d + 3$), $r_h = \max\big(0,\, r - d_{G_{\text{np}}}(h)\big)$ holds for every $h \in Z_0$, and **$r_h = r$** holds for every $h \in Z_{\min}$ (since $N_C(h) \subseteq P$ by `PARTIAL_PURE_AND_BIDEGREED_ERC.md` Theorem A.1).

Let $\mathcal{B}$ be the $(d + 1)$-uniform multihypergraph of pure low neighborhoods $\beta_G$ on $Z_0$ (with multiplicities $m_{\mathcal{B}}(B) = m_{\beta_G}(B)$).

### Lemma 1 (Avoidance Identity & Pivot-Floor Annihilation)
1. **(Avoidance Identity)** Under (H2), for every $A \in \binom{Z_0}{d}$, every $h \in A$, and every constant-coefficient differential operator $L(\partial_b)$,
   $$
   \mathcal{D}_A (L \Phi) = -\left(\sum_{\substack{B \in \binom{Z_0}{d+1} \\ B \supset A \setminus \{h\},\; h \notin B}} \partial_{b_B}\right) (L \Phi). \tag{AV}
   $$
   In particular, every nonzero monomial of $\mathcal{D}_A (L \Phi)$ has $b$-degree at $h$ equal to that of some nonzero monomial of $L \Phi$, so $\mathcal{D}_A$ preserves any support-wide $b$-degree lower bound at $h$.
2. **(Pivot-Floor Annihilation)** Let $\mathcal{R}$ be any real vector space (e.g. $\mathbb{R}[a]$), let $P \in \mathcal{R}[b_B : B \in \binom{Z_0}{d+1}]$ be a polynomial, and fix $h \in Z_0$ and $r_h \in \mathbb{Z}_{\ge 0}$ such that every nonzero monomial $b^\beta$ in $P$ has $d_\beta(h) \ge r_h$. If $0 \le s \le r_h$ and $\mathcal{D}_{A_1} \cdots \mathcal{D}_{A_s} P = 0$ for every tuple $A_1, \dots, A_s \in \binom{Z_0}{d}$, then **$P = 0$**.

### Theorem 2 (Overlapping-Face Annihilation `(OFA)`)
Under (MU) and (H2), fix any site $h \in Z_0$ with support-wide $b$-degree floor $r_h \ge 0$. For every integer $s \ge 1$ and every tuple of $d$-subsets $A_1, \dots, A_s \in \binom{Z_0}{d}$ satisfying $h \in A_1 \cap \cdots \cap A_s$,
$$
s > q - r_h \quad \Longrightarrow \quad \mathcal{D}_{A_1} \cdots \mathcal{D}_{A_s} \Phi = 0. \tag{OFA}
$$

### Corollary 3 (Unconditional Closure of $q \le r$, Codegree Wall, and Multigraph Minimum-Incidence Wall)
Suppose $G$ admits a nonisomorphic edge-deck rival $H$ in the pure bipartite or frozen partial-pure Box 2A setting.
1. **(Closure of the equality case $q = r$ — all $d \ge 1$)**
   - In **pure bipartite Box 2A** ($r \ge d + 2$): necessarily **$q \ge r + 1$** (so every **$q \le r$**, in particular every $q \le d + 2$, is **unconditionally edge-reconstructible** for all $d \ge 1$).
   - In **frozen partial-pure Box 2A** ($r \ge d + 3$): if $q \le r$, then no $h \in Z_{\min}$ has a pure neighbor $x \in N_C(h)$ whose neighborhood contains a site $k \in N_C(x) \setminus \{h\}$ with $d_{G_{\text{np}}}(k) = 0$; and, independently, necessarily $q > r - \max_{z \in Z_0} d_{G_{\text{np}}}(z)$ (so any $G$ violating either condition is **edge-reconstructible**; note that when $N_L \ne \varnothing$, `BOX2A_OPERATOR_CLOSURE.md` Theorem 1 forces $\max_{z \in Z_0} d_{G_{\text{np}}}(z) \ge 1$, so the second condition is already subsumed by $q < r$ from `PARTIAL_PURE_AND_BIDEGREED_ERC.md` Theorem A.3).
2. **(Hypergraph Codegree Wall — all $d \ge 1$)** For every $i \in Z_{\min}$ and every $h \in Z_0 \setminus \{i\}$, define the pure-hypergraph codegree $c_{\mathcal{B}}(i, h) := \sum_{B \supseteq \{i, h\}} m_{\mathcal{B}}(B)$. Whenever $c_{\mathcal{B}}(i, h) \ge 1$,
   $$
   q \ge r_h + c_{\mathcal{B}}(i, h). \tag{CW}
   $$
   In pure bipartite Box 2A, $q \ge r + c_{\mathcal{B}}(i, h)$ holds for **every** $i \in Z_{\min}$ and $h \in Z_0 \setminus \{i\}$ (including $c_{\mathcal{B}}(i, h) = 0$, by Part 1).
3. **($d = 1$ Multigraph Minimum-Incidence Wall)** When $d = 1$, for every site $h \in Z_0$ with $c_h := \sum_{i \in Z_{\min} \setminus \{h\}} m_{\mathcal{B}}(ih) \ge 1$ (convention $m_{\mathcal{B}}(hh) = 0$ since $\mathcal{B}$ is loopless),
   $$
   q \ge r_h + c_h. \tag{MIW}
   $$
   In pure bipartite $d = 1$ Box 2A, **$q \ge r + \max_{h \in Z_0} \sum_{i \in Z_{\min} \setminus \{h\}} m_{\mathcal{B}}(ih)$** (in particular: $q = r$ is impossible; $q = r + 1$ forces every site to have at most one total incidence to $Z_{\min}$, counting multiplicity; and any multiplicity-$\mu$ edge incident to $Z_{\min}$ forces $q \ge r + \mu$).

### Theorem 4 (Translated-Polynomial Active-Site Degree Bounds)
Introduce formal translation variables $\mathbf{s} = (s_A)_{A \in \binom{Z_0}{d}}$ and define the translated polynomial
$$
\Psi(\mathbf{s}; a, b) := \Phi\!\left(a,\; \Big(b_B + \sum_{A \in \binom{B}{d}} s_A\Big)_{B \in \binom{Z_0}{d+1}}\right).
$$
Then under (MU) and (H2), viewed as a polynomial in $\mathbf{s}$ over $\mathbb{R}[a, b]$:
1. $\deg_{\mathbf{s}}(\Psi) \le q$;
2. for **every** site $h \in Z_0$ with support-wide $b$-degree floor $r_h \le q$, the partial total degree of $\Psi$ in the overlapping-face variables $\{s_A : h \in A\}$ satisfies
   $$
   \deg_{\{s_A : h \in A\}}(\Psi) \le q - r_h. \tag{TD}
   $$
   In particular, in pure bipartite Box 2A at the threshold $q = r + 1$: when $d = 1$, $\Psi$ is **multiaffine** in $(s_{\{h\}})_{h \in Z_0}$ (degree $\le 1$ in every individual site variable); when $d \ge 2$, every monomial $\prod_{j=1}^k s_{A_j}$ appearing in $\Psi$ has **pairwise disjoint** $d$-faces $A_1, \dots, A_k$ (a matching in $\binom{Z_0}{d}$).

---

## 2. Proofs

### Step 1. Proof of Lemma 1

1. **Proof of (AV):** Fix $A \in \binom{Z_0}{d}$ and $h \in A$, and put $R := A \setminus \{h\} \in \binom{Z_0}{d - 1}$. Partitioning the $(d + 1)$-subsets $B \supset R$ according to whether $h \in B$ (equivalently $B \supset R \cup \{h\} = A$) or $h \notin B$ gives the operator identity
   $$
   \mathcal{H}_R = \mathcal{D}_A + \sum_{\substack{B \in \binom{Z_0}{d+1} \\ B \supset R,\; h \notin B}} \partial_{b_B}.
   $$
   Because partial derivatives commute, for every constant-coefficient operator $L(\partial_b)$ we have $\mathcal{H}_R (L \Phi) = L (\mathcal{H}_R \Phi) = 0$ by (H2), which rearranges immediately to (AV). Since every $\partial_{b_B}$ on the right-hand side of (AV) has $h \notin B$, differentiating a monomial $b^\beta$ with respect to $b_B$ leaves $d_\beta(h) = \sum_{B' \ni h} m_\beta(B')$ unchanged.

2. **Proof of Part 2 (Pivot-Floor Annihilation):** If $s = 0$, the empty operator product is the identity, so $P = 0$ immediately. Assume $1 \le s \le r_h$, and suppose for contradiction that $P \ne 0$. Among all monomials $b^\beta$ occurring with nonzero coefficient in $P$ (as a polynomial over $\mathcal{R}$), choose one, $b^{\beta_0}$ (with coefficient $c_0 \in \mathcal{R} \setminus \{0\}$), that **minimizes** the $h$-degree $r' := d_{\beta_0}(h) \ge r_h \ge s$.
   Because $\mathcal{D}_{A_1} \cdots \mathcal{D}_{A_s} P = 0$ for all $A_1, \dots, A_s \in \binom{Z_0}{d}$, applying $r' - s \ge 0$ additional face operators shows that
   $$
   \mathcal{D}_{A_1} \cdots \mathcal{D}_{A_{r'}} P = 0 \qquad \forall\, A_1, \dots, A_{r'} \in \binom{Z_0}{d}. \tag{1}
   $$
   List the $r'$ occurrences (counted with multiplicity) of hyperedges containing $h$ in the multiset $\beta_0$ as $B_1, \dots, B_{r'}$, define the $d$-faces $A_j := B_j \setminus \{h\}$ ($1 \le j \le r'$, so $h \notin A_j$), and put $\beta_{\text{res}} := \beta_0 - \{\!\{B_1, \dots, B_{r'}\}\!\}$ (so $d_{\beta_{\text{res}}}(h) = 0$).

   Expand $\mathcal{D}_{A_1} \cdots \mathcal{D}_{A_{r'}} = \sum_{z_1 \in Z_0 \setminus A_1} \cdots \sum_{z_{r'} \in Z_0 \setminus A_{r'}} \partial_{b_{A_1 \cup \{z_1\}}} \cdots \partial_{b_{A_{r'} \cup \{z_{r'}\}}}$ and extract the coefficient of $b^{\beta_{\text{res}}}$ in (1). A single tuple $(z_1, \dots, z_{r'})$ differentiates the unique monomial $b^\beta$ with $\beta := \beta_{\text{res}} + \{\!\{A_1 \cup \{z_1\}, \dots, A_{r'} \cup \{z_{r'}\}\}\!\}$, multiplying its coefficient $c_\beta \in \mathcal{R}$ in $P$ by the strictly positive integer $\prod_B \frac{m_\beta(B)!}{m_{\beta_{\text{res}}}(B)!} \ge 1$. Since $d_{\beta_{\text{res}}}(h) = 0$ and $h \notin A_j$ for every $j$, we have
   $$
   d_\beta(h) = \big|\{j \in \{1, \dots, r'\} : z_j = h\}\big| \le r'.
   $$
   By minimality of $r'$ across all nonzero monomials of $P$, every tuple with $c_\beta \ne 0$ must satisfy $d_\beta(h) \ge r'$, forcing $z_1 = z_2 = \dots = z_{r'} = h$ and hence $\beta = \beta_0$ **uniquely**. Therefore
   $$
   0 = [b^{\beta_{\text{res}}}](\mathcal{D}_{A_1} \cdots \mathcal{D}_{A_{r'}} P) = \left(\prod_B \frac{m_{\beta_0}(B)!}{m_{\beta_{\text{res}}}(B)!}\right) c_0,
   $$
   contradicting $c_0 \ne 0$ (since $\mathcal{R}$ is a real vector space and the integer multiplier is $\ge 1$). Thus $P = 0$. $\square$

---

### Step 2. Proof of Theorem 2 (Overlapping-Face Annihilation `(OFA)`)

Fix $h \in Z_0$ with support-wide $b$-degree floor $r_h \ge 0$, let $s \ge 1$ satisfy $s > q - r_h$, and let $A_1, \dots, A_s \in \binom{Z_0}{d}$ all contain $h$.
- If $s \ge q + 1$, then $\mathcal{D}_{A_1} \cdots \mathcal{D}_{A_s} \Phi = 0$ holds directly by (MU).
- Assume $1 \le s \le q$, and set $P := \mathcal{D}_{A_1} \cdots \mathcal{D}_{A_s} \Phi \in \mathbb{R}[a][b]$. Applying (AV) inductively $s$ times (using $h \in A_j$ for each $j = 1, \dots, s$) expresses $P$ as
  $$
  P = (-1)^s \left(\prod_{j = 1}^s \sum_{\substack{B \in \binom{Z_0}{d+1} \\ B \supset A_j \setminus \{h\},\; h \notin B}} \partial_{b_B}\right) \Phi.
  $$
  Because every partial derivative in this product avoids rows containing $h$, every nonzero monomial $b^\beta$ in $P$ inherits the $h$-degree floor of $\Phi$: $d_\beta(h) \ge r_h$. On the other hand, putting $s' := q + 1 - s \ge 1$, (MU) implies that for every tuple $C_1, \dots, C_{s'} \in \binom{Z_0}{d}$,
  $$
  \mathcal{D}_{C_1} \cdots \mathcal{D}_{C_{s'}} P = \mathcal{D}_{C_1} \cdots \mathcal{D}_{C_{s'}} \mathcal{D}_{A_1} \cdots \mathcal{D}_{A_s} \Phi = 0.
  $$
  Since $s > q - r_h$ means $s' = q + 1 - s \le r_h$, Lemma 1 Part 2 (with $\mathcal{R} = \mathbb{R}[a]$) immediately forces $P = 0$. $\square$

---

### Step 3. Proof of Corollary 3

1. **Proof of Part 1 ($q \le r$ closure):**
   - **Pure bipartite Box 2A:** Here $r_z = r$ for every $z \in Z_0$. Suppose for contradiction that $q \le r$. For every $A \in \binom{Z_0}{d}$, since $d \ge 1$, pick any $h \in A$; then $s = 1 > 0 \ge q - r = q - r_h$, so Theorem 2 gives $\mathcal{D}_A \Phi = 0$ for **every** $A \in \binom{Z_0}{d}$. Since $1 \le r$ (as $r \ge d + 2 \ge 3$), Lemma 1 Part 2 applied at any site $h_0 \in Z_0$ with $s = 1 \le r_{h_0}$ yields $\Phi = 0$, contradicting $f(G) > 0$. Hence $q \ge r + 1$.
   - **Frozen partial-pure Box 2A ($r \ge d + 3$):** Suppose $q \le r$, $h \in Z_{\min}$ (so $d_{G_{\text{np}}}(h) = 0$ and $r_h = r$), $x \in N_C(h) \subseteq P$ has neighborhood $B_1 \in \beta_G$, and some $k \in B_1 \setminus \{h\}$ satisfies $d_{G_{\text{np}}}(k) = 0$ (hence $r_k = r$). Put $A_1 := B_1 \setminus \{h\} \ni k$. Since $1 > 0 \ge q - r = q - r_k$, Theorem 2 gives $\mathcal{D}_{A_1} \Phi = 0$. Now list the remaining $r - 1$ pure rows of $\beta_G$ containing $h$ as $B_2, \dots, B_r$ and put $A_j := B_j \setminus \{h\}$ ($2 \le j \le r$) and $\beta_{\text{res}} := \beta_G - \{\!\{B_1, \dots, B_r\}\!\}$. Because $\mathcal{D}_{A_1} \Phi = 0$, we have $\mathcal{D}_{A_1} \mathcal{D}_{A_2} \cdots \mathcal{D}_{A_r} \Phi = 0$. Yet extracting $[a^{\alpha_G} b^{\beta_{\text{res}}}](\mathcal{D}_{A_1} \cdots \mathcal{D}_{A_r} \Phi)$ yields, up to the strictly positive factor $\big(\prod_A m_{\alpha_G}(A)! \, \prod_B m_{\beta_{\text{res}}}(B)!\big)^{-1}$, the exact unweighted sum over $(z_1, \dots, z_r) \in \prod_{j=1}^r (Z_0 \setminus A_j)$ (as in `BOX2A_OPERATOR_CLOSURE.md` Step 4.2 eq. (3)); because $d_{G_{\text{np}}}(h) = 0$, $d_{\beta_{\text{res}}}(h) = 0$, and $h \notin A_j$, every nonzero completion must raise $h$ back to $\ge r$, forcing $z_1 = \dots = z_r = h$ uniquely and yielding $f(G) = 0$, contradiction! *(Independently, if $q \le r - \max_{z \in Z_0} d_{G_{\text{np}}}(z)$, every $z \in Z_0$ satisfies $q \le r_z$, so $1 > q - r_z$ gives $\mathcal{D}_A \Phi = 0$ for every $A \in \binom{Z_0}{d}$, and Lemma 1 Part 2 at $h \in Z_{\min}$ with $s = 1 \le r$ immediately forces $\Phi = 0$.)*

2. **Proof of Part 2 (Hypergraph Codegree Wall):**
   Fix $i \in Z_{\min}$ (so $d_{G_{\text{np}}}(i) = 0$ and $d_{\beta_G}(i) = r$) and $h \in Z_0 \setminus \{i\}$ with $c := c_{\mathcal{B}}(i, h) \ge 1$. List all $c$ occurrences (with multiplicity) of hyperedges in $\beta_G$ containing $\{i, h\}$ as $B_1, \dots, B_c$, set $A_j := B_j \setminus \{i\}$ ($1 \le j \le c$), and put $\beta_{\text{res}} := \beta_G - \{\!\{B_1, \dots, B_c\}\!\}$. Notice $h \in A_1 \cap \cdots \cap A_c$ and $i \notin A_j$ for every $j$. Extracting $[a^{\alpha_G} b^{\beta_{\text{res}}}](\mathcal{D}_{A_1} \cdots \mathcal{D}_{A_c} \Phi)$ yields (up to the strictly positive factor $(\prod_A m_{\alpha_G}(A)! \prod_B m_{\beta_{\text{res}}}(B)!)^{-1}$)
   $$
   \sum_{z_1 \in Z_0 \setminus A_1} \cdots \sum_{z_c \in Z_0 \setminus A_c} f\Big(X_{\alpha_G,\; \beta_{\text{res}} + \{\!\{A_1 \cup \{z_1\}, \dots, A_c \cup \{z_c\}\}\!\}}\Big). \tag{2}
   $$
   In $\beta_{\text{res}}$, site $i$ has $b$-degree $r - c$ (and $d_{G_{\text{np}}}(i) = 0$). Every nonzero term in (2) must restore $i$'s core degree to $\ge r$, using only $c$ added incidences across $A_1 \cup \{z_1\}, \dots, A_c \cup \{z_c\}$; hence $z_1 = \dots = z_c = i$ uniquely! Thus the sum in (2) equals $f(G) > 0$, proving $\mathcal{D}_{A_1} \cdots \mathcal{D}_{A_c} \Phi \ne 0$. By Theorem 2 (with $s = c$ and $h \in \bigcap_{j=1}^c A_j$), we must have $c \le q - r_h$, i.e. $q \ge r_h + c_{\mathcal{B}}(i, h)$.

3. **Proof of Part 3 ($d = 1$ Multigraph Minimum-Incidence Wall):**
   Set $d = 1$, and fix $h \in Z_0$ with $c_h := \sum_{i \in Z_{\min} \setminus \{h\}} m_{\mathcal{B}}(ih) \ge 1$. By pure disjointness (`BOX2A_OPERATOR_CLOSURE.md` Corollary 5 / `PARTIAL_PURE_AND_BIDEGREED_ERC.md` Theorem A.3), no edge of $\mathcal{B}$ joins two vertices of $Z_{\min}$, so $h \notin Z_{\min}$. List all $c_h$ occurrences (with multiplicity) of edges in $\beta_G$ joining $h$ to $Z_{\min}$ as $e_1 = \{i_1, h\}, \dots, e_{c_h} = \{i_{c_h}, h\}$, and put $\beta_{\text{res}} := \beta_G - \{\!\{e_1, \dots, e_{c_h}\}\!\}$.
   Because every deleted face $e_j \setminus \{i_j\}$ equals the **same** singleton $\{h\}$, we apply $\mathcal{D}_{\{h\}}^{c_h}$ to $\Phi$ and extract $[a^{\alpha_G} b^{\beta_{\text{res}}}]$, obtaining (up to a strictly positive factorial constant)
   $$
   \sum_{z_1 \in Z_0 \setminus \{h\}} \cdots \sum_{z_{c_h} \in Z_0 \setminus \{h\}} f\Big(X_{\alpha_G,\; \beta_{\text{res}} + \{\!\{\{h, z_1\}, \dots, \{h, z_{c_h}\}\}\!\}}\Big). \tag{3}
   $$
   In $\beta_{\text{res}}$, every $i \in Z_{\min}$ has $d_{G_{\text{np}}}(i) = 0$ and $b$-degree $r - m_{\mathcal{B}}(ih)$, so the total core-degree deficit below $r$ across $Z_{\min}$ equals $\sum_{i \in Z_{\min}} m_{\mathcal{B}}(ih) = c_h$. Because each of the $c_h$ added edges $\{h, z_j\}$ supplies at most one incidence to $Z_{\min}$, every nonzero tuple $(z_1, \dots, z_{c_h})$ in (3) must hit each $i \in Z_{\min}$ with exact multiplicity $m_{\mathcal{B}}(ih)$ (and hit no vertex outside $Z_{\min}$). Therefore **every** nonzero tuple in (3) produces the exact same multiset $\beta = \beta_G$ and contributes $f(G) > 0$. Since there are $\frac{c_h!}{\prod_{i \in Z_{\min}} m_{\mathcal{B}}(ih)!} \ge 1$ such tuples, the sum in (3) is strictly positive, proving $\mathcal{D}_{\{h\}}^{c_h} \Phi \ne 0$. Applying Theorem 2 with $s = c_h$ and $A_1 = \dots = A_{c_h} = \{h\}$ forces $c_h \le q - r_h$, i.e. $q \ge r_h + c_h$. $\square$

---

### Step 4. Proof of Theorem 4 (Translated-Polynomial Active-Site Degree Bounds)

By the chain rule, for every $A \in \binom{Z_0}{d}$,
$$
\frac{\partial}{\partial s_A} \Psi(\mathbf{s}; a, b) = \sum_{\substack{B \in \binom{Z_0}{d+1} \\ B \supset A}} (\partial_{b_B} \Phi)\!\left(a,\; \Big(b_{B'} + \sum_{A' \in \binom{B'}{d}} s_{A'}\Big)_{B'}\right) = (\mathcal{D}_A \Phi)\!\left(a,\; \Big(b_{B'} + \sum_{A' \in \binom{B'}{d}} s_{A'}\Big)_{B'}\right).
$$
Iterating shows that for any tuple $A_1, \dots, A_k \in \binom{Z_0}{d}$,
$$
\frac{\partial^k \Psi}{\partial s_{A_1} \cdots \partial s_{A_k}}(\mathbf{s}; a, b) = (\mathcal{D}_{A_1} \cdots \mathcal{D}_{A_k} \Phi)\!\left(a,\; \Big(b_{B'} + \sum_{A' \in \binom{B'}{d}} s_{A'}\Big)_{B'}\right).
$$
1. By (MU), every $(q + 1)$-st partial derivative of $\Psi$ in $\mathbf{s}$ vanishes identically, so $\deg_{\mathbf{s}}(\Psi) \le q$.
2. Fix any $h \in Z_0$ with $r_h \le q$. For any $s := q - r_h + 1 \ge 1$ faces $A_1, \dots, A_s$ all containing $h$, Theorem 2 gives $\mathcal{D}_{A_1} \cdots \mathcal{D}_{A_s} \Phi = 0$, so every $(q - r_h + 1)$-st partial derivative of $\Psi$ with respect to $\{s_A : h \in A\}$ vanishes identically. Hence $\deg_{\{s_A : h \in A\}}(\Psi) \le q - r_h$.

In pure bipartite Box 2A at $q = r + 1$, we have $q - r_h = 1$ for every $h \in Z_0$: thus no monomial of $\Psi$ in $\mathbf{s}$ can contain two factors $s_{A_1} s_{A_2}$ (including $s_{A_1}^2$) with $A_1 \cap A_2 \ne \varnothing$, meaning $\Psi$ is multiaffine at $d = 1$ and supported on matchings of $\binom{Z_0}{d}$ at $d \ge 2$. $\square$
