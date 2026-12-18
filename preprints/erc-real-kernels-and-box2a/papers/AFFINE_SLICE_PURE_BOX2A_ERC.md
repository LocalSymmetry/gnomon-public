# Affine Translation-Slice Obstructions, `exp17` Reconciliation, Higher-$d$ Small-Site Closures, and Large-$N$ Sharpness in Pure Box 2A ERC

Research note · 18 December 2026 · Complete self-contained resolution of earlier (`xhigh`) Round 5 Priority 4 (Sections VIII, IX, and XIII) — all main theorems (Theorems 1 and 3–7, together with Proposition 2.2–2.3 and the Theorem-4 proof of Proposition 2.4) are 100% computer-free, while Proposition 2.1's uniqueness count for $\ker(\mathcal{H}_\varnothing)$ at $(4, 1, 6, 2)$ and the sharpness table in §4 use exact linear algebra (`exp41`, `exp42`): (1) exact ERC-to-incidence dictionary for Pure Bipartite and Frozen Partial-Pure Box 2A, (2) exact reconciliation of `exp17` ($Q_1^2$) with the four-site bound $q \ge 4r$, (3) unconditional closures ($N \le 2d$ for all $d \ge 1$, and $d = 1, N = 3$), exact sharp hyperplane bounds ($d = 1, N = 4 \implies q \ge 4r$; $d = 2, N = 5 \implies q \ge 5r$), elementary Segre/Bézout smooth-quadric descent ($d = 1, N = 5 \implies q \ge 3r$), and the general all-$d$ affine-slice polar-tensor spanning theorem (proving $d = 1, q = r + 1, N \le 2r + 1$ and its higher-$d$ lift constructively via harmonic functions on $Z \setminus S$), and (4) complete audit and $S_N$-invariant verification of earlier §IX large-$N$ algebraic falsifier against `(MU)+(H2)+(OFA)+(TD)`. Built directly on `BOX2A_OPERATOR_CLOSURE.md`, `ZERO_FLOOR_AND_D1_MULTIGRAPH_ERC.md`, and `OVERLAPPING_FACE_ANNIHILATION_ERC.md`, and verified computationally by `exp41_reconcile_exp17_and_slice.py` and `exp42_test_higher_d_slice_and_large_N.py`.

---

## 1. Setup, Global Incidence System, and Main Theorems

Fix integers $d \ge 1$ and $N \ge d + 1$, and let $Z := \{1, \dots, N\}$ be a finite set of **sites**. Introduce commuting polynomial variables
$$
x = (x_A)_{A \in \binom{Z}{d}}, \qquad y = (y_B)_{B \in \binom{Z}{d+1}},
$$
together with the subset-inclusion (Johnson) linear maps
$$
A : \mathbb{R}^{\binom{Z}{d}} \to \mathbb{R}^{\binom{Z}{d+1}}, \quad (A z)_B := \sum_{I \in \binom{B}{d}} z_I, \qquad
A_- : \mathbb{R}^{\binom{Z}{d-1}} \to \mathbb{R}^{\binom{Z}{d}}, \quad (A_- u)_I := \sum_{J \in \binom{I}{d-1}} u_J.
$$
For a bihomogeneous polynomial $F(x, y) \in \mathbb{R}[x, y]$ of bidegree $(q, p)$ ($q \ge 0$, $p \ge 1$) and nonnegative site floors $\mathbf{r} = (r_1, \dots, r_N) \in \mathbb{Z}_{\ge 0}^N$, consider the **global pure incidence system**:
$$
\mathcal{U} F := \sum_{B \in \binom{Z}{d+1}} (Ax)_B \, \partial_{y_B} F = 0, \tag{25}
$$
$$
D_J F := \sum_{\substack{I \in \binom{Z}{d} \\ I \supset J}} \partial_{x_I} F = 0 \qquad \forall\, J \in \binom{Z}{d - 1}, \tag{26}
$$
$$
F \in \bigcap_{h = 1}^N \big(y_B : B \in \binom{Z}{d+1},\; h \in B\big)^{r_h}. \tag{33}
$$
When $r_1 = \dots = r_N = r$, we speak of the **uniform floor $r$**. Notice that (25)+(26) immediately imply the $(d - 1)$-link down equations
$$
\mathcal{H}_J F := \sum_{\substack{B \in \binom{Z}{d+1} \\ B \supset J}} \partial_{y_B} F = 0 \qquad \forall\, J \in \binom{Z}{d - 1}, \tag{H2}
$$
because $[D_J, \mathcal{U}] = 2 \mathcal{H}_J$, as well as the $(q + 1)$-fold mixed-cut annihilation
$$
\mathcal{D}_{A_1} \cdots \mathcal{D}_{A_{q+1}} F = 0 \qquad \forall\, A_1, \dots, A_{q+1} \in \binom{Z}{d}, \qquad \mathcal{D}_A := \sum_{\substack{B \in \binom{Z}{d+1} \\ B \supset A}} \partial_{y_B}, \tag{MU}
$$
and hence (under (33)) Overlapping-Face Annihilation `(OFA)` and Translated-Polynomial Degree Bounds `(TD)` (`OVERLAPPING_FACE_ANNIHILATION_ERC.md` Theorems 2 and 4).

### Theorem 1 (Exact ERC-to-Incidence Dictionary — Pure Bipartite and Frozen Partial-Pure Box 2A)
Let $G$ be a finite simple isolate-free graph with $m \ge 4$ edges, minimum degree $d = \delta(G) \ge 1$, $M = V_d(G)$ ($q = |M|$), $L = V_{d+1}(G)$, $Z = V_{\ge d+2}(G)$ ($N = |Z|$), core $C = G - M$, $r := \min_{h \in Z} d_C(h)$, and $Z_{\min} := \{h \in Z : d_C(h) = r\}$. Suppose $G$ admits a nonisomorphic edge-deck rival $H$.
1. **Pure bipartite Box 2A** ($M, L, Z$ independent, $E(M, L) = \varnothing$, $r \ge d + 2$): Fixing a partition $V(G) = M_0 \sqcup L_0 \sqcup Z_0$ ($|M_0| = q$, $|L_0| = p = |L|$, $|Z_0| = N$), the factorial-normalized rival polynomial
   $$
   F(x, y) := \Phi(x, y) = \sum_{(\alpha, \beta)} \frac{f(X_{\alpha, \beta})}{\prod_A m_\alpha(A)! \, \prod_B m_\beta(B)!} \, x^\alpha y^\beta
   $$
   is a **nonzero $S_N$-invariant** bihomogeneous polynomial of bidegree $(q, p)$ (with $p \ge 1$) that **literally satisfies (25), (26), and (33) with uniform floor $r_h = r$ for every $h \in Z_0$**. (Here every core edge incident to $h \in Z_0$ is an $L$-edge, so $d_C(h) = |N_G(h) \cap L| = d_\beta(h)$ with zero core-vs-$L$ discrepancy.)
2. **Frozen partial-pure Box 2A** ($M, Z$ independent, $E(M, L) = \varnothing$, $r \ge d + 3$, arbitrary $G[L]$, $P = \{v \in L : N_G(v) \subseteq Z\} \ne \varnothing$, $N_L = L \setminus P$, $G_{\mathrm{np}} := G[N_0 \cup Z_0]$ frozen): the frozen factorial-normalized polynomial $\Phi_{\mathrm{np}}(x, y)$ of bidegree $(q, |P|)$ ($|P| \ge 1$) is nonzero and satisfies **(25), (26), and (33) with site-dependent floors**
   $$
   r_h := \max\big(0,\; r - d_{G_{\mathrm{np}}}(h)\big) \qquad (h \in Z_0),
   $$
   where in particular **$r_h = r$ holds for every $h \in Z_{\min}$**.

Consequently, every polynomial nonexistence theorem for (25)+(26)+(33) yields an **unconditional edge-reconstruction theorem** in Pure Bipartite Box 2A (and, in site-dependent form, in Frozen Partial-Pure Box 2A).

---

### Proposition 2 (Exact Reconciliation of `exp17` ($Q_1^2$) with the Four-Site Bound $q \ge 4r$)
At $d = 1, N = 4$, define the three matching products and sums
$$
A := y_{01} y_{23},\quad s_A := y_{01} + y_{23}, \qquad
B := y_{02} y_{13},\quad s_B := y_{02} + y_{13}, \qquad
C := y_{03} y_{12},\quad s_C := y_{03} + y_{12},
$$
and the homogeneous degree-$3$ polynomial
$$
Q_1(y) := \det \begin{pmatrix} 1 & s_A & A \\ 1 & s_B & B \\ 1 & s_C & C \end{pmatrix}
= y_{01} y_{23}(y_{02} + y_{13} - y_{03} - y_{12})
+ y_{02} y_{13}(y_{03} + y_{12} - y_{01} - y_{23})
+ y_{03} y_{12}(y_{01} + y_{23} - y_{02} - y_{13}).
$$
1. The unique nonzero `(H2)` solution at $(N, d, p, r) = (4, 1, 3, 1)$ is $Q_1(y)$ (up to scalar), and the unique nonzero `(H2)` solution at $(N, d, p, r) = (4, 1, 6, 2)$ found by `exp17_inspect_q_r_plus_1.py` is **$Q_1(y)^2$** (73 monomials, up to scalar).
2. Exact earlier diagnostics on $Q_1(y)$ and $Q_1(y)^2$:
   - $\mathcal{H}_\varnothing(Q_1) = \mathcal{H}_\varnothing(Q_1^2) = 0$ and $(\sum_{i=0}^3 \partial_{x_i}) Q_1^2 = 0$ (trivially, as $Q_1^2$ has $x$-degree $0$);
   - $\operatorname{ord}_{(y_{hi}: i \ne h)}(Q_1) = 1$ and $\operatorname{ord}_{(y_{hi}: i \ne h)}(Q_1^2) = 2$ for every $h \in \{0, 1, 2, 3\}$;
   - under $y = y^0 + Az$, $s_B - s_C, s_C - s_A, s_A - s_B$ are independent of $z$, so **$\deg_z Q_1(y^0 + Az) = 2$** and **$\deg_z Q_1^2(y^0 + Az) = 4$** (hence $Q_1^2$ satisfies `(MU)` at $q = 4$ and `(OFA)` $\mathcal{D}_h^3(Q_1^2) = 0$ with $\mathcal{D}_h^2(Q_1^2) \ne 0$);
   - **$\mathcal{U}(Q_1) \ne 0$** (explicitly, $[x_0 y_{02} y_{23}](\mathcal{U} Q_1) = +1 \ne 0$; 24 nonzero terms) and **$\mathcal{U}(Q_1^2) = 2 Q_1 \, \mathcal{U}(Q_1) \ne 0$** (240 nonzero terms).
3. **Why `exp17` did not contradict $q \ge 4r$:** `exp17` (calling `exp15_verify_round3.py`) tested a single $x$-free polynomial $F_\alpha(y)$ under `(H2)+(MU)+(33)` alone, **dropping the $x$-variables and $\mathcal{U} F = 0$ (25)**. Without (25), the slice $P(z) = F_\alpha(y^0 + Az)$ loses the translation invariance $z \mapsto z + t x$ and lives in the **3-dimensional** quotient $\mathbb{R}^4 / \langle \mathbf{1} \rangle \cong \mathbb{R}^3$ rather than the 2-dimensional plane $V = \mathbb{R}^4 / \langle x, \mathbf{1} \rangle \cong \mathbb{R}^2$. Because $y^0_{ij} = y^0_{ji}$ is symmetric, all four star-zero lines $\ell_0, \dots, \ell_3 \subset \mathbb{R}^4 / \langle \mathbf{1} \rangle$ lie on the single smooth quadric $Q_1(y^0 + Az) = 0$ of degree $2$, so $Q_1^2$ has $z$-degree $4$.
4. **No global extension exists at $p = 6, r = 2$ for ANY $q \ge 0$:** Because $\deg_z P \le \min(q, p)$ (Lemma 2.1), Theorem 4 directly rules out every nonzero global solution to (25)+(26)+(33) at $N = 4, r = 2$ whenever $\min(q, p) < 8$ — in particular at $p = 6$ for **any** $q \ge 0$, completely computer-free! (Independently, since $\ker(\mathcal{H}_\varnothing)$ at $(N, d, p, r) = (4, 1, 6, 2)$ is 1-dimensional and spanned by $Q_1^2$ by `exp41`, any solution of bidegree $(q, 6)$ would factor as $F(x, y) = g(x) Q_1(y)^2$, forcing $0 = \mathcal{U}(F) = g(x) \mathcal{U}(Q_1^2) \implies g(x) = 0$.)

---

### Theorem 3 (Unconditional Small-Site Closures: $N \le 2d$ for All $d \ge 1$, and $d = 1, N = 3$)
Let $F(x, y)$ be a nonzero bihomogeneous polynomial of bidegree $(q, p)$ with $p \ge 1$.
1. **($N \le 2d$ — all $d \ge 1$, `(H2)` alone):** If $N \le 2d$ and $F$ satisfies `(H2)` ($\mathcal{H}_J F = 0$ for all $|J| = d - 1$), then **$F = 0$** (for every $q \ge 0$, $p \ge 1$, and every floor $\mathbf{r} \ge 0$).
2. **($d = 1, N = 3$):** If $d = 1, N = 3$ and $F$ satisfies (25), (26), and (33) with $\max_{h \in \{1,2,3\}} r_h \ge 1$, then **$F = 0$** (for every $q \ge 0$ and $p \ge 1$).

In particular, every pure bipartite Box 2A graph (and every frozen partial-pure Box 2A graph with $P \ne \varnothing$) having $|Z| \le 2d$ (or $d = 1, |Z| = 3$) is **unconditionally edge-reconstructible**.

---

### Theorem 4 (Exact Sharp Hyperplane Bounds at $(d = 1, N = 4)$ and $(d = 2, N = 5)$)
Let $F(x, y) \ne 0$ satisfy (25), (26), and (33) with site floors $\mathbf{r} = (r_1, \dots, r_N)$.
1. **($d = 1, N = 4$):** Necessarily
   $$
   \min(q, p) \ge r_1 + r_2 + r_3 + r_4 \qquad (\text{in particular } q, p \ge 4r \text{ for uniform floor } r). \tag{35}
   $$
   This bound is **exact and sharp** for every $\mathbf{r} \in \mathbb{Z}_{\ge 0}^4 \setminus \{\mathbf{0}\}$: defining for each $h \in \{1, 2, 3, 4\}$ (with $\{i, j, k\} = \{1, 2, 3, 4\} \setminus \{h\}$)
   $$
   L_h(x, y) := \det \begin{pmatrix} y_{hi} & x_i & 1 \\ y_{hj} & x_j & 1 \\ y_{hk} & x_k & 1 \end{pmatrix},
   $$
   the polynomial $F_*(x, y) := \prod_{h=1}^4 L_h(x, y)^{r_h}$ is nonzero, has bidegree $(\sum r_h, \sum r_h)$ ($p \ge 1$), and satisfies (25)+(26)+(33) (and is strictly $S_4$-invariant whenever $r_1 = r_2 = r_3 = r_4$ with even-permutation cyclic ordering of $(i, j, k)$).
2. **($d = 2, N = 5$):** Necessarily
   $$
   \min(q, p) \ge r_1 + r_2 + r_3 + r_4 + r_5 \qquad (\text{in particular } q, p \ge 5r \text{ for uniform floor } r). \tag{35'}
   $$
   This bound is **exact and sharp** for every $\mathbf{r} \in \mathbb{Z}_{\ge 0}^5 \setminus \{\mathbf{0}\}$: for each $h \in \{1, \dots, 5\}$, letting $\{a, b, c, e\} = \{1, \dots, 5\} \setminus \{h\}$ and choosing the basis $\gamma_{h, 1} = e_{ab} - e_{bc} + e_{ce} - e_{ea}$, $\gamma_{h, 2} = e_{ac} - e_{cb} + e_{be} - e_{ea}$ of the 2-dimensional alternating 4-cycle space $\mathcal{H}_2(Z \setminus \{h\})$, the bilinear form
   $$
   L_h(x, y) := \langle \gamma_{h, 2}, x \rangle \sum_{S \in \binom{Z \setminus \{h\}}{2}} (\gamma_{h, 1})_S \, y_{\{h\} \cup S}
   - \langle \gamma_{h, 1}, x \rangle \sum_{S \in \binom{Z \setminus \{h\}}{2}} (\gamma_{h, 2})_S \, y_{\{h\} \cup S}
   $$
   satisfies $\mathcal{U}(L_h) = 0$, $D_{\{v\}}(L_h) = 0$ ($\forall v$), and $L_h \in (y_B : h \in B)$, so $F_*(x, y) := \prod_{h=1}^5 L_h(x, y)^{r_h}$ is nonzero of bidegree $(\sum r_h, \sum r_h)$ ($p \ge 1$) and satisfies (25)+(26)+(33).

---

### Theorem 5 (Exact Five-Site Bound at $d = 1, N = 5$ via Smooth-Quadric Bézout Descent)
If $d = 1, N = 5$ and $F(x, y) \ne 0$ satisfies (25), (26), and (33) with site floors $(r_1, \dots, r_5)$, then
$$
q \ge \left\lceil \frac{3}{5} (r_1 + r_2 + r_3 + r_4 + r_5) \right\rceil \qquad (\text{in particular } q \ge 3r \text{ for uniform floor } r). \tag{N5}
$$
*(Remark on sharpness: on the fixed affine slice $P \in \bigcap_{h=1}^5 I(\ell_h)^r$ in $V \cong \mathbb{R}^3$, symmetric $y^0_{ij} = y^0_{ji}$ produces a 2-dimensional pencil of cubics at $r = 1, q = 3$ and a $(r+1)$-dimensional family of degree-$3r$ surfaces, so $q \ge 3r$ is **exact** for the slice alone; in contrast, over $\mathbb{Q}(\tau)$ in the full global system (25)+(26)+(33) at $r = 1$, $q = 3$ still has nullity $0$ and the first global solutions appear at $q = 4$ — see Section 4.)*

---

### Theorem 6 (General All-$d$ Affine-Slice Polar-Tensor Spanning Theorem)
Let $d \ge 1$, $N \ge 2d + 1$, and let $F(x, y) \ne 0$ satisfy (25), (26), and (33) with site floors $(r_1, \dots, r_N)$. For any integer $M \ge 0$, denote by
$$
h_d(M) := \dim \mathcal{H}_d([M]) = \begin{cases} 0 & \text{if } M \le 2d - 1, \\[4pt] \displaystyle \binom{M}{d} - \binom{M}{d - 1} & \text{if } M \ge 2d \end{cases}
$$
the dimension of harmonic functions on $d$-subsets of an $M$-element ground set. Then for **every** subset of sites $S \subseteq Z$ of size $k = |S| \ge 1$ satisfying
$$
h_d(N - k) \le k, \tag{SP}
$$
necessarily
$$
(k - 1) q \ge \sum_{h \in S} r_h. \tag{PT}
$$

**Immediate Corollaries (all unconditional for Pure Bipartite Box 2A, and for Frozen Partial-Pure Box 2A whenever $|Z_{\min}| \ge k$):**
1. **($d = 1$ general ratio bound and earlier eq. (36) at $q = r + 1$):** For $d = 1$ ($N \ge 3$, with $N \le 2$ already closed by Theorem 3.1), condition (SP) is $N - k - 1 \le k \iff N \le 2k + 1$ (holding automatically when $k = N$). Thus for uniform floor $r$:
   - setting $k = \lceil (N - 1)/2 \rceil$ gives **$q \ge \left\lceil \frac{k}{k - 1} r \right\rceil$** for all $N \ge 4$ (and $F = 0$ at $N = 3$, where $k = 1$);
   - at $q = r + 1$, taking $k = \min(r, N)$ (note if $3 \le N < r$, then $k = N$ gives $h_1(0) = 0 \le N$ and $(N - 1)(r + 1) < N r$) forces $F = 0$ whenever **$N \le 2r + 1$** (earlier eq. (36));
   - more generally, for any excess $e = q - r \ge 1$, taking $k = \min\!\big(\lfloor \frac{r - 1}{e} \rfloor + 1,\; N\big)$ forces $F = 0$ whenever **$N \le 2 \left\lfloor \frac{r - 1}{e} \right\rfloor + 3$**.
2. **(Higher-$d$ small-site closure at $q = r + 1$):** For any $d \ge 1$, uniform floor $r \ge 1$, and $q = r + 1$, taking $k = \min(r, N)$ in (SP)+(PT) for $N \ge 2d + 1$ (with $N \le 2d$ already closed by Theorem 3.1) gives **$F = 0$ whenever**
   $$
   N - r \le 2d - 1 \qquad \text{or} \qquad \binom{N - r}{d} - \binom{N - r}{d - 1} \le r. \tag{36-d}
   $$
   In particular, $N \le r + 2d - 1$ always forces $F = 0$; at $d = 2$, $F = 0$ for $N \le 6$ ($r = 2$), $N \le 7$ ($r = 3$), **$N \le 8$** ($r = 4$, first real Box 2A floor $r = d + 2$), and $N \le 10$ ($r = 5$); at $d = 3$, $F = 0$ for **$N \le 11$** ($r = 5$, first real Box 2A floor).
3. **(Higher-$d$ general ratio bound):** Letting $k_{\min}(N, d) := \min \{k \ge 2 : h_d(N - k) \le k\}$, uniform floor $r$ forces $q \ge \left\lceil \frac{k_{\min}}{k_{\min} - 1} r \right\rceil$ (e.g., at $d = 2, N = 6$: $k_{\min} = 2 \implies q \ge 2r$; at $d = 2, N = 7$: $k_{\min} = 3 \implies q \ge \lceil \frac{3}{2} r \rceil$; at $d = 3, N = 7$: $k_{\min} = 2 \implies q \ge 2r$).

---

### Theorem 7 (Large-$N$ Algebraic Obstruction to Uniform $q = r + 1$ Closure at $d = 1$)
Fix any integer $q \ge 2$ and set $d = 1$ and uniform floor $r = q - 1$ (i.e. $q = r + 1$). Define the explicit condition upper bound
$$
C(N, q) := N \binom{N + q - 2}{q} \sum_{j = 0}^{q - 2} (q - j + 1) \binom{N - 3 + j}{j} = O_q(N^{2q - 1}), \tag{39}
$$
and the disjoint-determinant space dimension $\binom{N - 1}{2q} = \Theta_q(N^{2q})$, as well as the full $(X, Z)$-kernel space (in the coordinates of Step 7.1)
$$
\mathcal{K}_q(N) := \bigoplus_{k = 0}^q \ker\!\Big(\mathcal{U} : \mathbb{Q}[X]_q \otimes \mathbb{Q}[Z]_k \to \mathbb{Q}[X]_{q+1} \otimes \mathbb{Q}[Z]_{k-1}\Big),
$$
whose exact dimension (by surjectivity of $\mathcal{U} = \sum_{i=1}^{N-1} X_i \partial_{Z_i}$ for $k \le q$) is $\dim \mathcal{K}_q(N) = \sum_{k=0}^q \big[\binom{N+q-2}{q}\binom{N+k-2}{k} - \binom{N+q-1}{q+1}\binom{N+k-3}{k-1}\big]$ (with $\binom{\cdot}{-1} = 0$).
1. Whenever $N \ge \max(5, 2q + 1)$ satisfies
   $$
   \binom{N - 1}{2q} > C(N, q) \tag{38}
   $$
   (which holds for all sufficiently large $N$; explicitly for $N \ge 45$ at $q = 2$, $N \ge 380$ at $q = 3$, and $N \ge 2558$ at $q = 4$, sharpened via $\dim \mathcal{K}_q(N) > C(N, q)$ to $N \ge 18, 69, 174$), there exists a **nonzero, $S_N$-invariant**, bihomogeneous polynomial $F(x, y) \in \mathbb{Q}[x, y]$ of $x$-degree $q$ (and some $y$-degree $p \ge 1$) satisfying **ALL of (25), (26), (33)** — and therefore **ALL of `(MU)`, `(H2)`, `(OFA)`, and `(TD)`** of `OVERLAPPING_FACE_ANNIHILATION_ERC.md`!
2. **Exact observed onset (`exp42`):** Over $\mathbb{Q}(\tau)$ at $q = 2, r = 1$, no global solution exists for $N \le 7$, a **unique** 1-dimensional symmetry-induced solution appears at **$N = 8$** (supported exclusively on squarefree multiaffine Schur terms $\{j = 0: 21,\; j = 1: 70,\; j = 2: 70\}$, vanishing for asymmetric $y^0$ and disappearing at $N = 9$), and a 16-dimensional family opens at $N = 10$. At $q = 3, r = 2$, even the affine slice has nullity $0$ for all $5 \le N \le 16$ and first opens at $N = 17$ (`nullity = 34`).
3. **Consequence for ERC:** No $N$-independent closure of $q = r + 1$ can follow from the global linear operator equations (25)+(26)+(33) (or `(MU)+(H2)+(OFA)+(TD)`) and $S_N$-invariance alone. Any proof closing $q = r + 1$ at large $N$ must exploit the **non-linear ERC support restrictions** violated by the large-$N$ falsifier: single unrooted core isomorphism class $\mathcal{B}(\beta) \cong \mathcal{B}$, orbit-load contiguity, and two-orbit full-graph support.

---

## 2. Preliminaries: Zariski Specialization, $\mathfrak{sl}_2$ Boolean Rank, and the Affine Translation Slice

### Lemma 0 (Elementary Zariski Specialization Principle)
Let $F(x, y) \in \mathbb{R}[x, y]$ be a nonzero polynomial in $(x, y) \in \mathbb{R}^a \times \mathbb{R}^b$, let $A : \mathbb{R}^a \to \mathbb{R}^b$ be any linear map, and let $D(x, y^0) \in \mathbb{R}[x, y^0]$ be a nonzero polynomial. Then there exists $(x, y^0) \in \mathbb{R}^a \times \mathbb{R}^b$ such that $D(x, y^0) \ne 0$ and the translation slice $P(z) := F(x, y^0 + Az) \in \mathbb{R}[z]$ is **not identically zero**.

*Proof.* Setting $z = 0$ gives $P(0) = F(x, y^0)$, which is a nonzero polynomial in $\mathbb{R}[x, y^0]$. Because $\mathbb{R}[x, y^0]$ is an integral domain and $\mathbb{R}$ is infinite, the nonzero polynomial $D(x, y^0) F(x, y^0)$ does not vanish identically on $\mathbb{R}^a \times \mathbb{R}^b$. Any $(x, y^0)$ with $D(x, y^0) F(x, y^0) \ne 0$ satisfies $D(x, y^0) \ne 0$ and $P(0) \ne 0$, hence $P \not\equiv 0$. $\square$

### Lemma 1 (Self-Contained Boolean $\mathfrak{sl}_2$ Rank Identities)
For any finite ground set $E$ of size $M \ge 0$, endow $\mathbb{R}^{2^E} = \bigoplus_{k=0}^M \mathbb{R}^{\binom{E}{k}}$ with the standard orthonormal basis $\{e_S : S \subseteq E\}$, and define the up- and down-operators $U(e_S) := \sum_{w \in E \setminus S} e_{S \cup \{w\}}$ and $D(e_S) := \sum_{w \in S} e_{S \setminus \{w\}}$ (so $D = U^*$ and $U|_{\binom{E}{k}} = W^{(E)}_{k, k+1}$, $U^2|_{\binom{E}{k}} = 2 W^{(E)}_{k, k+2}$).
1. On every level $k \in \{0, \dots, M\}$, $[D, U] = (M - 2k) I$, hence for every $v \in \mathbb{R}^{\binom{E}{k}}$,
   $$
   \|U v\|^2 - \|D v\|^2 = (M - 2k) \|v\|^2. \tag{SL2}
   $$
2. If $2k < M$, then $U : \mathbb{R}^{\binom{E}{k}} \to \mathbb{R}^{\binom{E}{k+1}}$ is injective and $D : \mathbb{R}^{\binom{E}{k+1}} \to \mathbb{R}^{\binom{E}{k}}$ is surjective.
3. If $2k > M$, then $D : \mathbb{R}^{\binom{E}{k}} \to \mathbb{R}^{\binom{E}{k-1}}$ is injective; in particular, the space of harmonic functions $\mathcal{H}_k(E) := \ker\big(D : \mathbb{R}^{\binom{E}{k}} \to \mathbb{R}^{\binom{E}{k-1}}\big)$ has exact dimension
   $$
   \dim \mathcal{H}_k(E) = \begin{cases} 0 & \text{if } M \le 2k - 1, \\[3pt] \binom{M}{k} - \binom{M}{k - 1} & \text{if } M \ge 2k. \end{cases}
   $$
4. If $2k + 2 \le M$, then $W^{(E)}_{k, k+2} = \frac{1}{2} U^2 : \mathbb{R}^{\binom{E}{k}} \to \mathbb{R}^{\binom{E}{k+2}}$ is injective.

*Proof.*
1. For any $S \in \binom{E}{k}$, expanding $D U(e_S)$ yields $(M - k) e_S$ (adding $w \notin S$ and deleting the same $w$) plus $\sum_{w \notin S, u \in S} e_{(S \cup \{w\}) \setminus \{u\}}$, whereas $U D(e_S)$ yields $k e_S$ plus the identical off-diagonal sum. Thus $[D, U] e_S = (M - 2k) e_S$, and taking $\langle v, [D, U] v \rangle$ with $D = U^*$ gives (SL2).
2. If $2k < M$, then $\|U v\|^2 = \|D v\|^2 + (M - 2k) \|v\|^2 \ge \|v\|^2$, so $\ker U = 0$ and $D = U^*$ is surjective.
3. If $2k > M$ (i.e. $M \le 2k - 1$), (SL2) gives $\|D v\|^2 = \|U v\|^2 + (2k - M) \|v\|^2 \ge \|v\|^2$, so $\mathcal{H}_k(E) = \ker D = 0$. If $M \ge 2k$, then $2(k - 1) < M$, so by Part 2 $D : \mathbb{R}^{\binom{E}{k}} \to \mathbb{R}^{\binom{E}{k-1}}$ is surjective and $\dim \ker D = \binom{M}{k} - \binom{M}{k-1}$.
4. Suppose $2k + 2 \le M$ and $U^2 v = 0$ for $v \in \mathbb{R}^{\binom{E}{k}}$. Applying (SL2) to $U v \in \mathbb{R}^{\binom{E}{k+1}}$ gives
   $$
   0 = \|U^2 v\|^2 = \|D U v\|^2 + \big(M - 2(k + 1)\big) \|U v\|^2 \ge \|D U v\|^2,
   $$
   forcing $D U v = 0$. Using $D U v = U D v + (M - 2k) v$ and taking the inner product with $v$ yields $0 = \|D v\|^2 + (M - 2k) \|v\|^2 \ge 2 \|v\|^2$, hence $v = 0$. $\square$

### Lemma 2 (General All-$d$ Affine Translation-Slice Reduction)
Assume $d \ge 1$, $N \ge 2d + 1$, and let $F(x, y) \in \mathbb{R}[x, y]$ be bihomogeneous of bidegree $(q, p)$ satisfying (25), (26), and (33) with site floors $(r_1, \dots, r_N)$. Fix $(x, y^0) \in \mathbb{R}^{\binom{Z}{d}} \times \mathbb{R}^{\binom{Z}{d+1}}$ with $x \notin \operatorname{im}(A_-)$, and define the translation slice
$$
P(z) := F(x,\; y^0 + A z) \qquad \left(z \in \mathbb{R}^{\binom{Z}{d}}\right).
$$
Then:
1. **(Degree bound)** $\deg_z P \le \min(q, p)$.
2. **(Quotient space)** $P(z)$ is invariant under translating $z$ by $\operatorname{im}(A_-) + \langle x \rangle$, hence factors through the quotient vector space
   $$
   V := \mathbb{R}^{\binom{Z}{d}} \big/ \big(\operatorname{im}(A_-) + \langle x \rangle\big), \qquad \dim V = \binom{N}{d} - \binom{N}{d - 1} - 1.
   $$
3. **(Star-zero affine subspaces & vanishing order)** For every site $h \in Z$, the set
   $$
   \Lambda_h := \left\{z \in \mathbb{R}^{\binom{Z}{d}} : (y^0 + A z)_B = 0 \;\;\forall\, B \in \binom{Z}{d+1} \text{ with } h \in B\right\}
   $$
   is a nonempty affine subspace of $\mathbb{R}^{\binom{Z}{d}}$ given explicitly in the coordinate split $z = (z^{(h)}, z^{(\bar{h})}) \in \mathbb{R}^{\binom{Z \setminus \{h\}}{d-1}} \times \mathbb{R}^{\binom{Z \setminus \{h\}}{d}}$ (where $z^{(h)}_R := z_{\{h\} \cup R}$ and $z^{(\bar{h})}_S := z_S$) by
   $$
   \Lambda_h = \left\{\big(z^{(h)},\; -y^{0, (h)} - W^{(Z \setminus \{h\})}_{d-1, d}\, z^{(h)}\big) : z^{(h)} \in \mathbb{R}^{\binom{Z \setminus \{h\}}{d-1}}\right\}, \qquad y^{0,(h)}_S := y^0_{\{h\} \cup S}. \tag{LH}
   $$
   Let $\ell_h := \pi(\Lambda_h) \subseteq V$ be its image under the quotient projection $\pi : \mathbb{R}^{\binom{Z}{d}} \to V$. Then
   $$
   P \in \bigcap_{h = 1}^N I(\ell_h)^{r_h} \subset \mathbb{R}[V]. \tag{34}
   $$
4. **(Exact annihilator of $\vec{\Lambda}_h + \operatorname{im}(A_-)$)** Under the standard pairing on $\mathbb{R}^{\binom{Z}{d}}$,
   $$
   \big(\vec{\Lambda}_h + \operatorname{im}(A_-)\big)^\perp = \mathcal{H}_d(Z \setminus \{h\})
   := \left\{\lambda \in \mathbb{R}^{\binom{Z}{d}} : \lambda_I = 0 \text{ if } h \in I,\; \text{and } (W^{(Z \setminus \{h\})}_{d-1, d})^\top \lambda^{(\bar{h})} = 0\right\}, \tag{ANN}
   $$
   of dimension $\binom{N - 1}{d} - \binom{N - 1}{d - 1}$. Consequently, whenever $x$ is not orthogonal to $\mathcal{H}_d(Z \setminus \{h\})$, $\ell_h \subseteq V$ has exact dimension $\binom{N-1}{d-1} - \binom{N-1}{d-2}$ (with the standard convention $\binom{N-1}{-1} = 0$ at $d = 1$) and exact codimension
   $$
   \operatorname{codim}_V(\ell_h) = \binom{N - 1}{d} - \binom{N - 1}{d - 1} - 1. \tag{COD}
   $$

*Proof.*
1. Since $F(x, y)$ has $y$-degree $p$ and $y^0 + A z$ is affine-linear in $z$, trivially $\deg_z P \le p$. By `BOX2A_OPERATOR_CLOSURE.md` Step 4.2, $\mathcal{U} F = 0$ implies $\mathcal{D}_{A_1} \cdots \mathcal{D}_{A_{q+1}} F = 0$ for all $A_1, \dots, A_{q+1} \in \binom{Z}{d}$. By the chain rule, $\partial_{z_I} P(z) = (\mathcal{D}_I F)(x, y^0 + Az)$, so every $(q + 1)$-st partial derivative of $P$ vanishes identically, giving $\deg_z P \le q$, hence $\deg_z P \le \min(q, p)$.
2. Because $\mathcal{U} F = 0$, the directional derivative of $t \mapsto F(x, y + t Ax)$ vanishes identically, so $P(z + tx) = F(x, y^0 + Az + t Ax) = P(z)$. Moreover, $[D_J, \mathcal{U}] = 2 \mathcal{H}_J$ (`ZERO_FLOOR_AND_D1_MULTIGRAPH_ERC.md` Step 2.1) implies $\mathcal{H}_J F = 0$ for all $|J| = d - 1$; since $(A(A_- u))_B = \sum_{I \in \binom{B}{d}} \sum_{J \in \binom{I}{d-1}} u_J = 2 \sum_{J \in \binom{B}{d-1}} u_J$, the directional derivative along $A(A_- u)$ equals $2 \sum_J u_J \mathcal{H}_J F = 0$, giving $P(z + A_- u) = P(z)$. Since $N \ge 2d + 1 \implies 2(d - 1) < N$, Lemma 1.2 gives $\dim \operatorname{im}(A_-) = \binom{N}{d - 1}$; as $x \notin \operatorname{im}(A_-)$, $\dim V = \binom{N}{d} - \binom{N}{d - 1} - 1$.
3. For $B = \{h\} \cup S$ ($S \in \binom{Z \setminus \{h\}}{d}$), the $d$-subsets of $B$ are $S$ and $\{h\} \cup R$ ($R \in \binom{S}{d-1}$), so $(y^0 + Az)_B = y^0_{\{h\} \cup S} + z_S + \sum_{R \in \binom{S}{d-1}} z_{\{h\} \cup R} = 0$ solves uniquely for $z^{(\bar{h})} = -y^{0,(h)} - W^{(Z \setminus \{h\})}_{d-1, d} z^{(h)}$, yielding (LH). By (33), $F(x, y)$ is a sum of products of $r_h$ linear forms $y_{\{h\} \cup S}$ times polynomials; substituting $y = y^0 + Az$ expresses $P(z)$ as a polynomial in the defining affine forms of $\Lambda_h$ of order $\ge r_h$, so $P \in I(\Lambda_h)^{r_h}$. Since $P$ is constant on cosets of $K := \operatorname{im}(A_-) + \langle x \rangle$, shifting the origin to $p_h \in \Lambda_h$ and choosing linear coordinates adapted to $K$ and $\vec{\Lambda}_h$ shows $P \in I(\Lambda_h)^{r_h} \cap \mathbb{R}[V] = I(\ell_h)^{r_h}$! *(Explicitly: write $V = W_1 \oplus W_2$ where $\vec{\ell}_h = W_2$, lift $W_2$ to a linear subspace $\widetilde{W}_2 \subseteq \vec{\Lambda}_h$—possible since $\pi|_{\vec{\Lambda}_h} : \vec{\Lambda}_h \to W_2$ is surjective—and lift $W_1$ arbitrarily so $\mathbb{R}^{\binom{Z}{d}} = \widetilde{W}_1 \oplus \widetilde{W}_2 \oplus K$ with $\vec{\Lambda}_h = \widetilde{W}_2 \oplus (\vec{\Lambda}_h \cap K)$; then $I(\Lambda_h)$ is generated by the $\widetilde{W}_1$-coordinates together with a complementary coordinate set inside $K$, so a polynomial depending only on $(\widetilde{W}_1, \widetilde{W}_2)$ belongs to $I(\Lambda_h)^{r_h}$ if and only if its $\widetilde{W}_1$-degree in every monomial is $\ge r_h$, i.e. it belongs to $I(\ell_h)^{r_h}$.)*
4. Split $\lambda = (\lambda^{(h)}, \lambda^{(\bar{h})})$ and $u = (u^{(h)}, u^{(\bar{h})}) \in \mathbb{R}^{\binom{Z \setminus \{h\}}{d-2}} \times \mathbb{R}^{\binom{Z \setminus \{h\}}{d-1}}$ (with $u^{(h)} = 0$ when $d = 1$). From (LH), $\lambda \perp \vec{\Lambda}_h \iff \lambda^{(h)} = (W^{(Z \setminus \{h\})}_{d-1, d})^\top \lambda^{(\bar{h})}$. In the same split, $(A_- u)^{(h)} = u^{(\bar{h})} + W^{(Z \setminus \{h\})}_{d-2, d-1} u^{(h)}$ and $(A_- u)^{(\bar{h})} = W^{(Z \setminus \{h\})}_{d-1, d} u^{(\bar{h})}$, so $\lambda \perp A_-(0, u^{(\bar{h})}) \iff \lambda^{(h)} = -(W^{(Z \setminus \{h\})}_{d-1, d})^\top \lambda^{(\bar{h})}$. Combining the two equations forces $\lambda^{(h)} = 0$ and $(W^{(Z \setminus \{h\})}_{d-1, d})^\top \lambda^{(\bar{h})} = 0$ (which automatically makes $\lambda \perp A_-(u^{(h)}, 0)$ as well). Since $|Z \setminus \{h\}| = N - 1 \ge 2d$, Lemma 1.3 gives $\dim \mathcal{H}_d(Z \setminus \{h\}) = \binom{N-1}{d} - \binom{N-1}{d-1}$. Imposing $\langle \lambda, x \rangle = 0$ drops the annihilator dimension by $1$ whenever $x \not\perp \mathcal{H}_d(Z \setminus \{h\})$, yielding (COD). $\square$

---

## 3. Proofs of Theorems 1–6 and Proposition 2

### Step 1. Proof of Theorem 1 (Exact ERC-to-Incidence Dictionary)
1. **Pure bipartite Box 2A ($r \ge d + 2$):** By `BOX2A_OPERATOR_CLOSURE.md` Theorem 4.1 and Step 4.1 (which establish full completion recognition without connectedness), $F = \Phi(x, y)$ is nonzero (since $f(G) > 0$), bihomogeneous of bidegree $(q, p)$ with $p = |L| \ge r \ge 3$, $S_N$-invariant (by isomorphism invariance of $f$ under relabeling $Z_0$), and satisfies $\mathcal{U} F = E \Phi = 0$, i.e. (25). By `ZERO_FLOOR_AND_D1_MULTIGRAPH_ERC.md` Step 2.1, $D_J F = 0$ holds for every $|J| = d - 1$, giving (26). Finally, every $X_{\alpha, \beta} \in \operatorname{supp}(f)$ has core $C(X_{\alpha, \beta}) \cong C(G)$, and because $r = \min_{h \in Z} d_C(h) \ge d + 2 > d + 1$, the partition $L_0 = V_{d+1}(C)$, $Z_0 = V_{\ge d+2}(C)$ is intrinsically determined by $C$; hence the $(d+1)$-uniform multihypergraph $\mathcal{B}(\beta)$ on $Z_0$ is isomorphic to $\mathcal{B}(\beta_G)$, forcing $d_\beta(h) = \sum_{B \ni h} m_\beta(B) \ge r$ for every $h \in Z_0$ and every nonzero monomial $x^\alpha y^\beta$ of $F$. This is verbatim (33) with uniform floor $r_h = r$.
2. **Frozen partial-pure Box 2A ($r \ge d + 3$, $P \ne \varnothing$):** By `PARTIAL_PURE_AND_BIDEGREED_ERC.md` Theorem A and `OVERLAPPING_FACE_ANNIHILATION_ERC.md` §1, $\Phi_{\mathrm{np}}(x, y)$ is nonzero of bidegree $(q, |P|)$ and satisfies $E \Phi_{\mathrm{np}} = 0$ (25) and $D_J \Phi_{\mathrm{np}} = 0$ (26) (deleting a selected edge $m_0 z_0$ leaves $m_0$ uniquely at degree $d - 1$, keeps all of $Z_0$ at degree $\ge d + 3$, and cannot attach $m_0$ to $M_0$ without creating a floor edge or to $L_0$ without raising $|Z(G')|$ to $|Z| + 1$ and giving that vertex of $Z(G')$ core degree $d + 1 < r$). Since every $X_{\alpha, \beta}^{\mathrm{np}} \in \operatorname{supp}(f)$ satisfies $d_\beta(h) + d_{G_{\mathrm{np}}}(h) = d_C(h) \ge r$, every nonzero monomial of $\Phi_{\mathrm{np}}$ has $d_\beta(h) \ge \max(0, r - d_{G_{\mathrm{np}}}(h)) =: r_h$, with $r_h = r$ for all $h \in Z_{\min}$ because $N_C(h) \subseteq P$ (`OVERLAPPING_FACE_ANNIHILATION_ERC.md` §1). $\square$

---

### Step 2. Proof of Proposition 2 (`exp17` Reconciliation)
Expand $Q_1(y) = A(s_B - s_C) + B(s_C - s_A) + C(s_A - s_B)$ directly into its 12 monomials (all with coefficients $\pm 1$):
$$
\begin{aligned}
Q_1(y) &= y_{01} y_{23} y_{02} + y_{01} y_{23} y_{13} - y_{01} y_{23} y_{03} - y_{01} y_{23} y_{12} \\
&\quad + y_{02} y_{13} y_{03} + y_{02} y_{13} y_{12} - y_{02} y_{13} y_{01} - y_{02} y_{13} y_{23} \\
&\quad + y_{03} y_{12} y_{01} + y_{03} y_{12} y_{23} - y_{03} y_{12} y_{02} - y_{03} y_{12} y_{13}.
\end{aligned}
$$
1. **Site floors:** Each of $A = y_{01} y_{23}$, $B = y_{02} y_{13}$, $C = y_{03} y_{12}$ contains an edge incident to every site $h \in \{0, 1, 2, 3\}$; hence $Q_1 \in \bigcap_{h=0}^3 (y_{hi}: i \ne h)^1$. Since $Q_1$ contains the monomial $y_{01} y_{02} y_{23}$ of $1$-degree $1$ (and symmetrically at every site), $\operatorname{ord}_{(y_{hi}: i \ne h)}(Q_1) = 1$, and by multiplicativity of the order valuation in $\mathbb{R}[y]$, $\operatorname{ord}_{(y_{hi}: i \ne h)}(Q_1^2) = 2$ for every $h \in \{0, 1, 2, 3\}$.
2. **`(H2)` invariance:** Under the uniform shift $y_{ij} \mapsto y_{ij} + t$, we have $s_M \mapsto s_M + 2t$ and $M \mapsto M + t s_M + t^2$ for each $M \in \{A, B, C\}$. In the $3 \times 3$ matrix defining $Q_1$, column 2 shifts by $2t \cdot (\text{col } 1)$ and column 3 shifts by $t \cdot (\text{col } 2) + t^2 \cdot (\text{col } 1)$, leaving the determinant identically invariant! Thus $\mathcal{H}_\varnothing(Q_1) = 0$ and $\mathcal{H}_\varnothing(Q_1^2) = 2 Q_1 \mathcal{H}_\varnothing(Q_1) = 0$.
3. **Exact $z$-degree:** Under $y_{ij} = y^0_{ij} + z_i + z_j$, put $\Sigma := z_0 + z_1 + z_2 + z_3$; then $s_A = y^0_{01} + y^0_{23} + \Sigma$, $s_B = y^0_{02} + y^0_{13} + \Sigma$, $s_C = y^0_{03} + y^0_{12} + \Sigma$. Hence the three differences $s_B - s_C, s_C - s_A, s_A - s_B$ are **completely independent of $z$** (they are the alternating 4-cycle invariants in $(\operatorname{im} A)^\perp$!). Meanwhile $A, B, C$ have $z$-degree $2$, so $\deg_z Q_1(y^0 + Az) \le 2$; explicitly, $[z_0 z_2] A = 1$, $[z_0 z_2] B = 0$, and $[z_0 z_2] C = 1$, giving $[z_0 z_2] Q_1(y^0 + Az) = (s_B - s_C) + (s_A - s_B) = s_A - s_C = (y^0_{01} + y^0_{23}) - (y^0_{03} + y^0_{12}) \not\equiv 0$. Hence $\deg_z Q_1(y^0 + Az) = 2$ and $\deg_z Q_1^2(y^0 + Az) = 4$. Consequently $\mathcal{D}_{i_1} \cdots \mathcal{D}_{i_5}(Q_1^2) = 0$ (`(MU)` at $q = 4$), and by `(OFA)`, $\mathcal{D}_h^3(Q_1^2) = 0$ for every $h$.
4. **Failure of $\mathcal{U}$:** Because $Q_1$ is independent of $x$, $(\sum_i \partial_{x_i}) Q_1^2 = 0$ trivially, whereas $\mathcal{U}(Q_1) = \sum_{h=0}^3 x_h \mathcal{D}_h Q_1$. Inspect the coefficient of $x_0 y_{02} y_{23}$ in $\mathcal{U}(Q_1)$, i.e. $[y_{02} y_{23}](\partial_{y_{01}} + \partial_{y_{02}} + \partial_{y_{03}}) Q_1$: in the 12-term expansion above, the only monomial of the form $y_{0j} y_{02} y_{23}$ ($j \in \{1, 2, 3\}$) is $+y_{01} y_{02} y_{23}$, so $[x_0 y_{02} y_{23}](\mathcal{U} Q_1) = +1 \ne 0$. Hence $\mathcal{U}(Q_1) \ne 0$, and since $\mathbb{R}[x, y]$ is a domain, $\mathcal{U}(Q_1^2) = 2 Q_1 \, \mathcal{U}(Q_1) \ne 0$.
5. **Uniqueness of $\ker(\mathcal{H}_\varnothing)$ at $(4, 1, 6, 2)$ and non-extensibility:** By exact linear algebra (`exp41`), $\dim \ker(\mathcal{H}_\varnothing) = 1$ at $(N, d, p, r) = (4, 1, 6, 2)$, spanned by $Q_1^2$. Since any solution $F(x, y)$ of (25)+(26)+(33) satisfies $\mathcal{H}_\varnothing F = 0$ on every $x$-coefficient, any solution at $p = 6, r = 2$ has the form $F(x, y) = g(x) Q_1(y)^2$; then $0 = \mathcal{U}(F) = g(x) \mathcal{U}(Q_1^2)$ forces $g(x) = 0$. $\square$

---

### Step 3. Proof of Theorem 3 (Unconditional Closures $N \le 2d$ and $d = 1, N = 3$)
1. **Case $N \le 2d$:** The vector of operators $(\mathcal{H}_J)_{J \in \binom{Z}{d-1}}$ equals $W_{d-1, d+1}^\top \nabla_y$, where $(W_{d-1, d+1})_{B, J} = \mathbf{1}_{J \subset B}$. Relabeling by complements $J \mapsto Z \setminus J$ (size $N - d + 1$) and $B \mapsto Z \setminus B$ (size $a := N - d - 1 \ge 0$), the matrix $W_{d-1, d+1}^\top$ is identical (up to row/column permutation) to $W^{(Z)}_{a, a+2}$! Because $N \le 2d$, we have
   $$
   2a + 2 = 2(N - d - 1) + 2 = 2N - 2d \le N.
   $$
   By Lemma 1.4, $W^{(Z)}_{a, a+2}$ is **injective** (full column rank $\binom{N}{d+1}$). Therefore $W_{d-1, d+1}^\top \nabla_y F = 0 \implies \nabla_y F = 0$, so $\partial_{y_B} F = 0$ for every $B \in \binom{Z}{d+1}$. Since $F$ is homogeneous of $y$-degree $p \ge 1$, Euler's identity $p F = \sum_B y_B \partial_{y_B} F = 0$ forces $F = 0$.
2. **Case $d = 1, N = 3$:** Assume without loss of generality that $r_1 \ge 1$. Put $D(x) := x_2 - x_3 \not\equiv 0$. By Lemma 0, if $F \ne 0$, there exists $(x, y^0)$ with $x_2 \ne x_3$ such that $P(z) = F(x, y^0 + Az) \not\equiv 0$. By Lemma 2, $P$ factors through $V = \mathbb{R}^3 / \langle x, \mathbf{1} \rangle$ (note $x \notin \langle \mathbf{1} \rangle$ as $x_2 \ne x_3$) and vanishes along the affine line $\ell_1 = \pi(\Lambda_1)$, whose direction vector in $\mathbb{R}^3$ is $v_1 = (1, -1, -1)$. Because
   $$
   \det \begin{pmatrix} 1 & x_1 & 1 \\ -1 & x_2 & 1 \\ -1 & x_3 & 1 \end{pmatrix} = 2(x_2 - x_3) \ne 0,
   $$
   we have $\operatorname{span}(v_1, x, \mathbf{1}) = \mathbb{R}^3$, so $\ell_1 = V$. Hence $P \equiv 0$, contradiction! $\square$

---

### Step 4. Proof of Theorem 4 (Exact Sharp Hyperplane Bounds at $(d=1, N=4)$ and $(d=2, N=5)$)

1. **Proof for $d = 1, N = 4$:**
   Suppose $F \ne 0$ satisfies (25)+(26)+(33) with floors $(r_1, r_2, r_3, r_4)$. Put $D(x) := \prod_{1 \le i < j \le 4} (x_i - x_j) \not\equiv 0$. By Lemma 0, choose $(x, y^0)$ with $D(x) \ne 0$ and $P(z) := F(x, y^0 + Az) \not\equiv 0$. By Lemma 2, $\deg_z P \le q$, $P$ factors through the 2-dimensional plane $V = \mathbb{R}^4 / \langle x, \mathbf{1} \rangle$, and $P \in \bigcap_{h=1}^4 I(\ell_h)^{r_h}$.
   For each $h \in \{1, 2, 3, 4\}$, the direction vector of $\Lambda_h$ is $v_h = 2 e_h - \mathbf{1} \equiv 2 e_h \pmod{\mathbf{1}}$. For any $h \ne k$ with $\{i, j\} = \{1, 2, 3, 4\} \setminus \{h, k\}$,
   $$
   \det [e_h \mid e_k \mid x \mid \mathbf{1}] = \pm \det \begin{pmatrix} x_i & 1 \\ x_j & 1 \end{pmatrix} = \pm (x_i - x_j) \ne 0.
   $$
   Hence $e_h \notin \langle x, \mathbf{1} \rangle$ (so each $\ell_h$ is a genuine 1-dimensional affine line in the plane $V$) and $e_h, e_k$ are linearly independent modulo $\langle x, \mathbf{1} \rangle$ (so $\ell_h$ and $\ell_k$ are not even parallel, let alone coincident!). Let $\widetilde{L}_h \in \mathbb{R}[V]_1$ be an affine-linear defining equation of $\ell_h$. Then $\widetilde{L}_1, \widetilde{L}_2, \widetilde{L}_3, \widetilde{L}_4$ are pairwise non-associate irreducible polynomials in the UFD $\mathbb{R}[V]$, and $P \in I(\ell_h)^{r_h} = (\widetilde{L}_h^{r_h})$ for each $h$ implies $\widetilde{L}_1^{r_1} \widetilde{L}_2^{r_2} \widetilde{L}_3^{r_3} \widetilde{L}_4^{r_4} \mid P$. Comparing total degrees gives
   $$
   \min(q, p) \ge \deg_z P \ge r_1 + r_2 + r_3 + r_4.
   $$
   *Sharpness:* For each $h \in \{1, 2, 3, 4\}$ with $\{i, j, k\} = \{1, 2, 3, 4\} \setminus \{h\}$, $L_h(x, y) = y_{hi}(x_j - x_k) + y_{hj}(x_k - x_i) + y_{hk}(x_i - x_j)$ is nonzero, lies in $(y_{hi}, y_{hj}, y_{hk})$, depends only on differences of $x$'s (so $D_\varnothing L_h = 0$), and satisfies
   $$
   \mathcal{U}(L_h) = (x_h + x_i)(x_j - x_k) + (x_h + x_j)(x_k - x_i) + (x_h + x_k)(x_i - x_j) = 0.
   $$
   By the Leibniz rule, $F_* := \prod_{h=1}^4 L_h^{r_h} \ne 0$ satisfies (25)+(26)+(33) with exact bidegree $(\sum r_h, \sum r_h)$.

2. **Proof for $d = 2, N = 5$:**
   Suppose $F \ne 0$ satisfies (25)+(26)+(33) with floors $(r_1, \dots, r_5)$. For each $h \in \{1, \dots, 5\}$, $\dim \mathcal{H}_2(Z \setminus \{h\}) = \binom{4}{2} - \binom{4}{1} = 2$, spanned by the two alternating 4-cycles $\gamma_{h, 1}, \gamma_{h, 2}$ on $Z \setminus \{h\}$ defined in Theorem 4.2. Set $D(x) := \prod_{h=1}^5 \langle \gamma_{h, 1}, x \rangle \not\equiv 0$. By Lemma 0, choose $(x, y^0)$ with $D(x) \ne 0$ and $P(z) := F(x, y^0 + Az) \not\equiv 0$.
   Because $\gamma_{1, 1} \in \mathcal{H}_2(Z \setminus \{1\}) \subseteq \operatorname{im}(A_-)^\perp$ while $\langle \gamma_{1, 1}, x \rangle \ne 0$, we have $x \notin \operatorname{im}(A_-)$, so $\dim V = \binom{5}{2} - \binom{5}{1} - 1 = 4$. For every $h \in \{1, \dots, 5\}$, $x \not\perp \mathcal{H}_2(Z \setminus \{h\})$ (as $\langle \gamma_{h, 1}, x \rangle \ne 0$), so by Lemma 2.4, $\operatorname{codim}_V(\ell_h) = \binom{4}{2} - \binom{4}{1} - 1 = 1$: each $\ell_h \subset V$ is an affine **hyperplane** whose normal covector in $V^* = (\operatorname{im}(A_-) + \langle x \rangle)^\perp$ is spanned by
   $$
   \lambda_h := \langle \gamma_{h, 2}, x \rangle \, \gamma_{h, 1} - \langle \gamma_{h, 1}, x \rangle \, \gamma_{h, 2} \ne 0
   $$
   (nonzero since $\gamma_{h, 1}, \gamma_{h, 2}$ are linearly independent and $\langle \gamma_{h, 1}, x \rangle \ne 0$).
   For any $h \ne k \in \{1, \dots, 5\}$, $\lambda_h$ and $\lambda_k$ are linearly independent: if $\lambda_h = c \lambda_k$ ($c \ne 0$), then $\lambda_h$ would be supported on $\binom{Z \setminus \{h, k\}}{2}$ (a triangle $K_3$) and belong to $\mathcal{H}_2(Z \setminus \{h, k\})$, which is $\{0\}$ by Lemma 1.3 (as $3 \le 2(2) - 1$), contradicting $\lambda_h \ne 0$. Thus the five hyperplanes $\ell_1, \dots, \ell_5 \subset V$ have pairwise non-proportional normal covectors, so their affine defining forms $\widetilde{L}_1, \dots, \widetilde{L}_5 \in \mathbb{R}[V]_1$ are pairwise non-associate irreducibles in the UFD $\mathbb{R}[V]$. Hence $\prod_{h=1}^5 \widetilde{L}_h^{r_h} \mid P$, giving $\min(q, p) \ge \deg_z P \ge \sum_{h=1}^5 r_h$.

   *Sharpness:* For each $h \in \{1, \dots, 5\}$, $L_h(x, y) = \sum_{S \in \binom{Z \setminus \{h\}}{2}} (\lambda_h)_S \, y_{\{h\} \cup S}$ is nonzero (coefficient of $x_{ac} y_{hab}$ is $+1$), lies in $(y_B : h \in B)$, satisfies $D_{\{v\}} L_h = 0$ for all $v \in Z$ (because $\gamma_{h, 1}, \gamma_{h, 2} \in \mathcal{H}_2(Z \setminus \{h\})$ annihilate $\operatorname{im}(A_-)$), and satisfies
   $$
   \mathcal{U}(L_h) = \sum_{S = \{u, w\} \subset Z \setminus \{h\}} (\lambda_h)_{uw} (x_{uw} + x_{hu} + x_{hw})
   = \langle \lambda_h, x \rangle + \sum_{u \in Z \setminus \{h\}} x_{hu} \underbrace{\sum_{w \in Z \setminus \{h, u\}} (\lambda_h)_{uw}}_{=\,0} = 0.
   $$
   By the Leibniz rule, $F_* := \prod_{h=1}^5 L_h^{r_h} \ne 0$ satisfies (25)+(26)+(33) with exact bidegree $(\sum r_h, \sum r_h)$. $\square$

---

### Step 5. Proof of Theorem 5 ($d = 1, N = 5$: $q \ge \lceil \frac{3}{5} \sum r_h \rceil$)

#### Step 5.1. Explicit witness for pairwise skewness and no four lines on a quadric
For $d = 1, N = 5$, assume $x_4 \ne x_5$. Then every $z \in \mathbb{R}^5$ has a unique representative modulo $\langle x, \mathbf{1} \rangle$ with coordinates $4$ and $5$ equal to $0$, giving linear coordinates $u = (u_1, u_2, u_3) \in \mathbb{R}^3 \cong V$ with entries rational in $(x, z)$ (denominator $x_4 - x_5$). Homogenize $V \hookrightarrow \mathbb{P}^3 = \mathbb{P}(V \oplus \mathbb{R})$ by $[u_1 : u_2 : u_3 : w]$, sending each affine line $\ell_h = p_h + \mathbb{R} v_h$ to the projective line $\widetilde{\ell}_h = \mathbb{P}(\operatorname{span}\{(p_h, 1), (v_h, 0)\})$.

1. **Pairwise skewness:** Two lines $\widetilde{\ell}_i, \widetilde{\ell}_j$ ($i < j$) are skew in $\mathbb{P}^3$ if and only if $(p_i, 1), (e_i, 0), (p_j, 1), (e_j, 0), (x, 0), (\mathbf{1}, 0)$ are linearly independent in $\mathbb{R}^6$, which reduces (subtracting $(p_j, 1)$ from $(p_i, 1)$ and expanding along $e_i, e_j$) to nonvanishing of the $3 \times 3$ determinant on $\{a, b, c\} = \{1, 2, 3, 4, 5\} \setminus \{i, j\}$:
   $$
   \Delta_{ij}(x, y^0) := \det \begin{pmatrix} y^0_{ja} - y^0_{ia} & x_a & 1 \\ y^0_{jb} - y^0_{ib} & x_b & 1 \\ y^0_{jc} - y^0_{ic} & x_c & 1 \end{pmatrix}.
   $$
   Setting $y^0_{ja} = 1$ (all other $y^0 = 0$) and $x_b = 1, x_c = 0$ gives $\Delta_{ij} = \pm 1 \ne 0$, so every $\Delta_{ij}(x, y^0) \not\equiv 0$ in $\mathbb{R}[x, y^0]$.

2. **No four lines on a quadric (explicit 2-entry hand witness):** Fix the 4-subset $S_0 = \{1, 2, 3, 4\}$, and evaluate at the explicit symmetric point
   $$
   x^* := (0, 0, 0, 1, -1), \qquad y^*_{14} = 2, \quad y^*_{35} = 4, \quad \text{all other } y^*_{ij} = 0.
   $$
   Here $x^*_4 - x^*_5 = 2 \ne 0$, and the projection $\pi(z) = (z_1 - \frac{z_4+z_5}{2},\; z_2 - \frac{z_4+z_5}{2},\; z_3 - \frac{z_4+z_5}{2})$ sends $\Lambda_1, \Lambda_2, \Lambda_3, \Lambda_4$ explicitly to:
   $$
   \ell_1 = \{(t, 1, 1)\}, \qquad \ell_2 = \{(0, t, 0)\}, \qquad \ell_3 = \{(2, 2, t)\}, \qquad \ell_4 = \{(u - 2, u, u)\}.
   $$
   Any quadratic polynomial $Q(u_1, u_2, u_3) \in \mathbb{R}[u_1, u_2, u_3]_{\le 2}$ vanishing along all three axis-parallel lines $\ell_1, \ell_2, \ell_3$ has zero $u_1^2, u_2^2, u_3^2$ coefficients; vanishing on $\ell_2 = (0, t, 0)$ kills the $u_2$ and constant terms; vanishing on $\ell_1 = (t, 1, 1)$ gives $c_{12} + c_{13} + d_1 = 0$ and $c_{23} + d_3 = 0$; vanishing on $\ell_3 = (2, 2, t)$ gives $2 c_{13} + 2 c_{23} + d_3 = 0$ and $4 c_{12} + 2 d_1 = 0$. Solving uniquely yields (up to scalar)
   $$
   Q_{123}(u_1, u_2, u_3) = u_1 u_2 + u_1 u_3 - 2 u_2 u_3 - 2 u_1 + 2 u_3.
   $$
   Evaluating on $\ell_4 = (u - 2, u, u)$ gives $Q_{123}(u - 2, u, u) = 4 - 4u \not\equiv 0$ (e.g. $Q_{123}(-2, 0, 0) = 4 \ne 0$)! Hence the $12 \times 10$ evaluation matrix imposing vanishing of a degree-$\le 2$ polynomial at $s \in \{0, 1, 2\}$ on each of $\ell_1, \ell_2, \ell_3, \ell_4$ has full column rank $10$ at $(x^*, y^*)$. Clearing the denominator $(x_4 - x_5)^2$ in its entries produces a nonzero $10 \times 10$ minor polynomial $M_{S_0}(x, y^0) \not\equiv 0$. For each $S \in \binom{[5]}{4}$, fix a permutation $\sigma_S \in S_5$ with $\sigma_S(S_0) = S$ and work in the $\sigma_S$-permuted chart $V \xrightarrow{\sim} \mathbb{R}^3$ killing coordinates $\sigma_S(4), \sigma_S(5)$ (valid on $x_{\sigma_S(4)} \ne x_{\sigma_S(5)}$); then the permuted polynomial $M_S(x, y^0) := M_{S_0}(\sigma_S^{-1} x, \sigma_S^{-1} y^0)$ is nonzero at $(\sigma_S \cdot x^*, \sigma_S \cdot y^*)$, and its nonvanishing intrinsically certifies that no quadric in $\mathbb{P}(V \oplus \mathbb{R})$ contains $\{\widetilde{\ell}_h : h \in S\}$.

Set $D(x, y^0) := \prod_{1 \le i < j \le 5} (x_i - x_j) \prod_{1 \le i < j \le 5} \Delta_{ij}(x, y^0) \prod_{|S| = 4} M_S(x, y^0) \not\equiv 0$. By Lemma 0, if $F \ne 0$, there exists $(x, y^0)$ where $D(x, y^0) \ne 0$ (so all charts $x_i \ne x_j$ are simultaneously valid, all five lines $\widetilde{\ell}_h$ are pairwise skew, and no four lie on a quadric) and $P(z) = F(x, y^0 + Az) \not\equiv 0$.

#### Step 5.2. Elementary smooth-quadric Bézout descent
Let $\widetilde{P} \in \mathbb{R}[u_1, u_2, u_3, w]_q$ be the degree-$q$ homogenization of $P \in \mathbb{R}[V]_{\le q}$. Because $P \in I(\ell_h)^{r_h}$ for every $h$, choosing affine coordinates on $V$ in which $\ell_h = \{v_1 = v_2 = 0\}$ preserves $(v_1, v_2)$-degree under homogenization, so $\widetilde{P} \in I(\widetilde{\ell}_h)^{r_h}$ for all $h = 1, \dots, 5$.

We prove by induction on $q \ge 0$ that for **any** five pairwise skew lines $\widetilde{\ell}_1, \dots, \widetilde{\ell}_5 \subset \mathbb{P}^3(\mathbb{R})$ with no four on a quadric, and any nonnegative integers $(r_1, \dots, r_5)$ with $R := \sum_{h=1}^5 r_h$, no nonzero homogeneous polynomial $\widetilde{P} \in \bigcap_{h=1}^5 I(\widetilde{\ell}_h)^{r_h}$ of degree $q$ can satisfy $3 R > 5 q$.

Suppose for contradiction that $(\widetilde{P}, q, (r_1, \dots, r_5))$ is a counterexample minimizing $q \ge 0$, and relabel so $r_1 \ge r_2 \ge r_3 \ge r_4 \ge r_5 \ge 0$. Then $5(r_1 + r_2 + r_3) \ge 3 R > 5 q$, so $r_1 + r_2 + r_3 > q$. (In particular, $q = 0$ is impossible since $r_1 \ge 1$ forces the constant $\widetilde{P}$ to vanish on $\widetilde{\ell}_1$; and $q = 1$ is impossible because if $r_1 \ge 2$ then $\widetilde{P} \equiv 0$, while if $r_1 = r_2 = 1$ a plane cannot contain two skew lines. Thus $q \ge 2$.)

- **Case 1 ($r_3 = 0$):** Then $r_4 = r_5 = 0$ and $r_1 + r_2 = R > q$. For every $p \in \mathbb{P}^3(\mathbb{R}) \setminus (\widetilde{\ell}_1 \cup \widetilde{\ell}_2)$, because $\widetilde{\ell}_1$ and $\widetilde{\ell}_2$ are skew, the planes $\operatorname{span}(p, \widetilde{\ell}_1)$ and $\operatorname{span}(p, \widetilde{\ell}_2)$ are distinct; their intersection is a line $M_p$ through $p$ meeting $\widetilde{\ell}_1$ and $\widetilde{\ell}_2$ in two distinct points $a_1 \ne a_2$. The binary form $\widetilde{P}|_{M_p}$ of degree $q$ vanishes at $a_1$ to order $\ge r_1$ and at $a_2$ to order $\ge r_2$; since $r_1 + r_2 > q$, $\widetilde{P}|_{M_p} \equiv 0$, so $\widetilde{P}(p) = 0$. Since $\mathbb{P}^3(\mathbb{R}) \setminus (\widetilde{\ell}_1 \cup \widetilde{\ell}_2)$ is dense, $\widetilde{P} \equiv 0$, contradiction.

- **Case 2 ($r_3 \ge 1$):** Choose two distinct points $p_1, p_2 \in \widetilde{\ell}_1(\mathbb{R})$. As in Case 1, each $p_i$ lies on a unique transversal line $M_i = \operatorname{span}(p_i, \widetilde{\ell}_2) \cap \operatorname{span}(p_i, \widetilde{\ell}_3)$ meeting $\widetilde{\ell}_2$ at $q_i$ and $\widetilde{\ell}_3$ at $r_i$. The lines $M_1, M_2$ are skew (otherwise they span a plane containing both $\widetilde{\ell}_1$ and at least one of $\widetilde{\ell}_2, \widetilde{\ell}_3$, since $q_1 = q_2$ and $r_1 = r_2$ would force $M_1 = M_2$, contradicting $p_1 \ne p_2$), so lifts of $(p_1, p_2, q_1, q_2)$ form a basis $(e_1, e_2, e_3, e_4)$ of $\mathbb{R}^4$; rescaling them so $r_1 = e_1 + e_3$ and $r_2 = e_2 + e_4$ brings the three lines into standard Segre coordinates:
  $$
  \widetilde{\ell}_1 = \{v_3 = v_4 = 0\}, \qquad \widetilde{\ell}_2 = \{v_1 = v_2 = 0\}, \qquad \widetilde{\ell}_3 = \{v_1 - v_3 = v_2 - v_4 = 0\}.
  $$
  The irreducible quadratic form $Q_{123} := v_1 v_4 - v_2 v_3$ vanishes on $\widetilde{\ell}_1, \widetilde{\ell}_2, \widetilde{\ell}_3$, and its real locus is parametrized by the Segre map $(s_0, s_1; t_0, t_1) \mapsto (s_0 t_0, s_0 t_1, s_1 t_0, s_1 t_1)$. For every fixed $(t_0, t_1) \ne (0, 0)$, the line $M_{(t_0, t_1)} : [s_0 : s_1] \mapsto [s_0 t_0 : s_0 t_1 : s_1 t_0 : s_1 t_1]$ meets $\widetilde{\ell}_1, \widetilde{\ell}_2, \widetilde{\ell}_3$ at the three distinct points $[1:0]$, $[0:1]$, $[1:1]$, so the degree-$q$ binary form $\widetilde{P}|_{M_{(t_0, t_1)}}$ vanishes to total order $\ge r_1 + r_2 + r_3 > q$ and hence vanishes identically. Thus $\widetilde{P}(s_0 t_0, s_0 t_1, s_1 t_0, s_1 t_1) \equiv 0$ on $\mathbb{R}^2 \times \mathbb{R}^2$. Substituting $(s_0, s_1; t_0, t_1) = (v_2, v_4; v_3, v_4)$ yields $\widetilde{P}(v_2 v_3, v_2 v_4, v_3 v_4, v_4^2) = 0$ identically in $\mathbb{R}[v_2, v_3, v_4]$. Writing $\widetilde{P} = \sum_{j=0}^q c_j(v_2, v_3, v_4) v_1^j$, the polynomial $v_4^q \widetilde{P}(v_1, v_2, v_3, v_4) = \sum_{j=0}^q c_j v_4^{q-j} (v_4 v_1)^j$ vanishes upon substituting $v_4 v_1 = v_2 v_3$, hence is divisible by $v_1 v_4 - v_2 v_3 = Q_{123}$ in $\mathbb{R}[v_1, v_2, v_3, v_4]$. Because $Q_{123}$ is irreducible and does not divide $v_4$, unique factorization gives **$Q_{123} \mid \widetilde{P}$** in $\mathbb{R}[v_1, v_2, v_3, v_4]$.

  Write $\widetilde{P} = Q_{123} \widetilde{P}_1$, where $\widetilde{P}_1 \ne 0$ has degree $q_1 = q - 2 \ge 0$.
  - For $h = 1, 2, 3$: in linear coordinates where $\widetilde{\ell}_h = \{w_1 = w_2 = 0\}$, $Q_{123}$ is homogeneous of degree $1$ in $(w_1, w_2)$ (explicitly $v_1 v_4 - v_2 v_3$ has $(v_3, v_4)$-degree $1$, $(v_1, v_2)$-degree $1$, and $(v_1 - v_3, v_2 - v_4)$-degree $1$ via $(v_1 - v_3) v_4 - (v_2 - v_4) v_3$!). Hence the lowest $(w_1, w_2)$-degree of $\widetilde{P}_1$ is one less than that of $\widetilde{P}$, giving $\widetilde{P}_1 \in I(\widetilde{\ell}_h)^{r_h - 1}$.
  - For $h = 4, 5$: because no four of $\widetilde{\ell}_1, \dots, \widetilde{\ell}_5$ lie on a quadric, $\widetilde{\ell}_h \not\subset \{Q_{123} = 0\}$. In linear coordinates where $\widetilde{\ell}_h = \{w_1 = w_2 = 0\}$, the restriction $Q_{123}(0, 0, w_3, w_4) \not\equiv 0$ has $(w_1, w_2)$-degree $0$; hence the lowest $(w_1, w_2)$-degree of $Q_{123} \widetilde{P}_1$ equals that of $\widetilde{P}_1$, giving $\widetilde{P}_1 \in I(\widetilde{\ell}_h)^{r_h}$!

  Thus $(\widetilde{P}_1, q - 2, (r_1 - 1, r_2 - 1, r_3 - 1, r_4, r_5))$ has $R_1 = R - 3$ and
  $$
  3 R_1 - 5 q_1 = 3(R - 3) - 5(q - 2) = (3 R - 5 q) + 1 > 0,
  $$
  contradicting minimality of $q$. Therefore $5 q \ge 3 R$, proving Theorem 5. $\square$

---

### Step 6. Proof of Theorem 6 (General All-$d$ Affine-Slice Polar-Tensor Spanning Theorem)

Fix $d \ge 1$, $N \ge 2d + 1$, and $S = \{h_1, \dots, h_k\} \subseteq Z$ ($k \ge 1$) satisfying $m_S := h_d(N - k) \le k$. Suppose for contradiction that $F \ne 0$ satisfies (25)+(26)+(33) with $(k - 1) q < \sum_{h \in S} r_h$. (If $r_h \ge q + 1$ for some $h$, then $P \in I(\ell_h)^{r_h}$ with $\deg P \le q$ forces $P \equiv 0$ immediately; hence assume $r_h \le q$ for all $h \in S$.)

#### Step 6.1. Exact annihilator of $\widetilde{L}_{h_1} + \cdots + \widetilde{L}_{h_k}$ and constructive Gram-matrix witness
For any $(x, y^0)$ with $x \notin \operatorname{im}(A_-)$, homogenize $V = \mathbb{R}^{\binom{Z}{d}} / (\operatorname{im}(A_-) + \langle x \rangle)$ to $\widetilde{V} := V \oplus \mathbb{R}$, so $\widetilde{V}^* = (\operatorname{im}(A_-) + \langle x \rangle)^\perp \times \mathbb{R}$. For each $h \in Z$, the homogenization $\widetilde{L}_h := \operatorname{span}\big(\{(p_h, 1)\} \cup (\vec{\ell}_h \times \{0\})\big) \subseteq \widetilde{V}$ (where $p_h := (0, -y^{0,(h)}) \in \Lambda_h$ from (LH)) has annihilator
$$
\widetilde{L}_h^\perp = \left\{(\lambda, c) \in \widetilde{V}^* : \lambda \perp \big(\vec{\Lambda}_h + \operatorname{im}(A_-) + \langle x \rangle\big) \text{ and } \langle \lambda, p_h \rangle + c = 0\right\}.
$$
By Lemma 2.4 (eq. (ANN)), intersecting over all $h \in S = \{h_1, \dots, h_k\}$ gives: $(\lambda, c) \in \big(\sum_{h \in S} \widetilde{L}_h\big)^\perp$ **if and only if**:
1. $\lambda_I = 0$ for every $I \in \binom{Z}{d}$ intersecting $S$, and $(W^{(Z \setminus S)}_{d-1, d})^\top (\lambda|_{Z \setminus S}) = 0$ — i.e., **$\lambda \in \mathcal{H}_d(Z \setminus S)$**;
2. $\langle \lambda, x \rangle = 0$;
3. $c = -\langle \lambda, p_{h_1} \rangle = \langle \lambda, y^{0,(h_1)} \rangle$ and **$\langle \lambda, y^{0,(h_j)} - y^{0,(h_1)} \rangle = 0$ for all $j = 2, \dots, k$**.

By Lemma 1.3, $\dim \mathcal{H}_d(Z \setminus S) = h_d(N - k) = m_S \le k$. Choose any fixed basis $\{v_1, \dots, v_{m_S}\}$ of $\mathcal{H}_d(Z \setminus S) \subseteq \mathbb{R}^{\binom{Z \setminus S}{d}}$, and also choose any fixed nonzero $\lambda_0 \in \mathcal{H}_d(Z)$ (which exists since $N \ge 2d + 1 \implies h_d(N) \ge \binom{2d+1}{d} - \binom{2d+1}{d-1} = C_{d+1} \ge 2$). Form the $m_S \times m_S$ matrix $G_S(x, y^0)$ (interpreted as the empty matrix of determinant $1$ if $m_S = 0$) whose rows are the inner products with $v_1, \dots, v_{m_S}$ of:
- row $1$: $x|_{Z \setminus S}$,
- row $j$ ($2 \le j \le m_S$): $(y^{0,(h_j)} - y^{0,(h_1)})|_{Z \setminus S}$.

We claim $\det G_S(x, y^0) \not\equiv 0$ in $\mathbb{R}[x, y^0]$. Indeed, for distinct $j, j' \in \{1, \dots, k\}$ and $I \in \binom{Z \setminus S}{d}$, the $(d + 1)$-subsets $\{h_j\} \cup I$ and $\{h_{j'}\} \cup I'$ are **disjoint families of variables** (since $I \cap S = \varnothing$, intersecting $\{h_j\} \cup I$ with $S$ uniquely recovers $h_j$!), and all are independent of $x$. Thus we may set:
$$
x^*_I := (v_1)_I \quad (I \subset Z \setminus S, \text{ if } m_S \ge 1), \qquad
y^*_{\{h_1\} \cup I} := 0, \qquad
y^*_{\{h_j\} \cup I} := (v_j)_I \quad (2 \le j \le m_S,\; I \subset Z \setminus S).
$$
At $(x^*, y^*)$, $G_S(x^*, y^*) = (\langle v_a, v_b \rangle)_{1 \le a, b \le m_S}$ is the Gram matrix of the linearly independent vectors $v_1, \dots, v_{m_S}$, which is strictly positive definite ($\det > 0$)!

Now define $D(x, y^0) := \langle \lambda_0, x \rangle \cdot \det G_S(x, y^0) \not\equiv 0$. By Lemma 0, there exists $(x, y^0)$ with $D(x, y^0) \ne 0$ and $P(z) := F(x, y^0 + Az) \not\equiv 0$. At this $(x, y^0)$:
- $\langle \lambda_0, x \rangle \ne 0$ with $\lambda_0 \in \mathcal{H}_d(Z) \subseteq \operatorname{im}(A_-)^\perp$ guarantees $x \notin \operatorname{im}(A_-)$;
- $\det G_S(x, y^0) \ne 0$ guarantees that conditions (1)–(3) above force $\lambda = 0$ and hence $c = 0$, proving $\big(\sum_{h \in S} \widetilde{L}_h\big)^\perp = \{0\}$, i.e.
  $$
  \widetilde{L}_{h_1} + \widetilde{L}_{h_2} + \cdots + \widetilde{L}_{h_k} = \widetilde{V}! \tag{SPAN}
  $$

#### Step 6.2. Polar-tensor pigeonhole contradiction
Let $\widetilde{P} \in \mathbb{R}[\widetilde{V}]_q$ be the degree-$q$ homogenization of $P \not\equiv 0$ (so $\widetilde{P} \not\equiv 0$ and $\widetilde{P} \in I(\widetilde{L}_h)^{r_h}$ for every $h \in S$), and let $\widehat{P} : \widetilde{V}^q \to \mathbb{R}$ be the unique symmetric $q$-linear polar form satisfying $\widehat{P}(v, \dots, v) = \widetilde{P}(v)$.

*Claim:* For every $h \in S$, $\widehat{P}(u_1, \dots, u_q) = 0$ whenever at least $q - r_h + 1$ arguments belong to $\widetilde{L}_h$.
*Proof of Claim:* Choose linear coordinates $(w_1, \dots, w_c, t_1, \dots, t_b)$ on $\widetilde{V}$ so that $\widetilde{L}_h = \{w_1 = \dots = w_c = 0\}$. Since $\widetilde{P} \in (w_1, \dots, w_c)^{r_h}$ is homogeneous of degree $q$, every monomial of $\widetilde{P}$ has degree $\ge r_h$ in the $w$-coordinates and hence degree $\le q - r_h$ in the $t$-coordinates. In the polarization of any monomial $w_{i_1} \cdots w_{i_a} t_{j_1} \cdots t_{j_{q-a}}$ ($a \ge r_h$), if $\ge q - r_h + 1 > q - a$ arguments lie in $\widetilde{L}_h$ (meaning all their $w$-coordinates vanish), then in every permutation of the $q$ arguments at least one argument from $\widetilde{L}_h$ must evaluate a $w$-coordinate, yielding $0$.

Now take any $v \in \widetilde{V}$. By (SPAN), write $v = w_1 + \cdots + w_k$ with $w_j \in \widetilde{L}_{h_j}$. Expanding by multilinearity,
$$
\widetilde{P}(v) = \widehat{P}(v, \dots, v) = \sum_{(j_1, \dots, j_q) \in \{1, \dots, k\}^q} \widehat{P}(w_{j_1}, \dots, w_{j_q}).
$$
Because $(k - 1) q < \sum_{h \in S} r_h$, we have $\sum_{j=1}^k (q - r_{h_j}) = k q - \sum_{h \in S} r_h < q$. By the generalized pigeonhole principle, every tuple $(j_1, \dots, j_q) \in \{1, \dots, k\}^q$ must repeat some index $j \in \{1, \dots, k\}$ at least $q - r_{h_j} + 1$ times, so every summand vanishes by the Claim! Thus $\widetilde{P}(v) = 0$ for all $v \in \widetilde{V}$, contradicting $\widetilde{P} \not\equiv 0$. Therefore $(k - 1) q \ge \sum_{h \in S} r_h$. $\square$

---

## 4. Proof of Theorem 7 (Large-$N$ Obstruction) and Exact Computational Sharpness

### Step 7. Proof of Theorem 7 (earlier §IX Dimension Count, $(\tau, z)$ Ideal Equivalence, and $S_N$-Symmetrization)

Fix $d = 1$, $q \ge 2$, $r = q - 1$, and $N \ge \max(5, 2q + 1)$.

1. **Exact $S_N$-equivariant splitting $y = \tau(y) + A z(y)$:**
   Because $N \ge 3$, $A : \mathbb{R}^N \to \mathbb{R}^{\binom{N}{2}}$ ($(Az)_{ij} = z_i + z_j$) is injective (Lemma 1.2). Explicitly, putting $s_i(y) := \sum_{j \ne i} y_{ij}$ and $S(y) := \sum_{a < b} y_{ab}$, the linear forms
   $$
   z_i(y) := \frac{1}{N - 2}\left(s_i(y) - \frac{1}{N - 1} S(y)\right), \qquad \tau_{ij}(y) := y_{ij} - z_i(y) - z_j(y)
   $$
   satisfy $z_i(Az) = z_i$ and $\tau_{ij}(Az) = 0$ identically, giving an $S_N$-equivariant invertible linear change of coordinates $\mathbb{R}^{\binom{N}{2}} \xrightarrow{\sim} (\operatorname{im} A)^\perp \oplus \mathbb{R}^N$, $y \mapsto (\tau(y), z(y))$.
   Set $X_i := x_i - x_N$ and $Z_i := z_i - z_N$ for $1 \le i \le N - 1$. In coordinates $(X_1, \dots, X_{N-1}, x_N; \tau, Z_1, \dots, Z_{N-1}, z_N)$:
   - $D_\varnothing = \sum_{i=1}^N \partial_{x_i} = \partial_{x_N}$ (so $D_\varnothing F = 0 \iff F$ depends only on $X_1, \dots, X_{N-1}$);
   - $\mathcal{H}_\varnothing = \sum_{a < b} \partial_{y_{ab}} = \frac{1}{2} \partial_{z_N}$ (so $\mathcal{H}_\varnothing F = 0 \iff F$ depends only on $\tau$ and $Z_1, \dots, Z_{N-1}$);
   - on polynomials in $(X, Z, \tau)$, $\mathcal{U} = \sum_{i=1}^{N-1} X_i \partial_{Z_i}$!

2. **Disjoint-determinant subspace over $\mathbb{Q}(\tau)$:**
   For each $2q$-subset $S = \{a_1 < b_1 < a_2 < b_2 < \dots < a_q < b_q\} \subseteq \{1, \dots, N - 1\}$, define
   $$
   B_S(X, Z) := \prod_{j = 1}^q (X_{a_j} Z_{b_j} - X_{b_j} Z_{a_j}) \in \mathbb{Q}[X, Z]. \tag{37}
   $$
   Clearly $\mathcal{U}(X_a Z_b - X_b Z_a) = X_a X_b - X_b X_a = 0$, so every $B_S$ satisfies (25)+(26)+(H2) identically and has bidegree $(q, q)$ in $(X, Z)$. Moreover, every monomial occurring in $B_S(X, Z)$ has total index support equal to $S$; since distinct $2q$-subsets $S \ne S'$ yield disjoint monomial supports, the $\binom{N - 1}{2q}$ polynomials $\{B_S\}$ are **linearly independent** over the function field $\mathbb{K} := \mathbb{Q}(\tau)$ (where $\tau$ ranges over a linear basis of $(\operatorname{im} A)^\perp$, of dimension $\binom{N}{2} - N$).

3. **Exact ideal equivalence in $(\tau, z)$ coordinates and linear condition count:**
   Fix any site $h \in \{1, \dots, N\}$. Because $y_{hi} = \tau_{hi} + z_h + z_i$ ($i \ne h$), make the invertible linear change of coordinates on $\mathbb{R}^{\binom{N}{2}}$ from $(\tau, z)$ to $(\tau, z_h, (w_i)_{i \ne h})$ where $w_i := \tau_{hi} + z_h + z_i = y_{hi}$. For fixed $(\tau, z_h)$, $\partial / \partial w_i = \partial / \partial z_i$ ($i \ne h$). Therefore, a polynomial $F(X, Z, \tau)$ satisfies $F \in (y_{hi} : i \ne h)^r = (w_i : i \ne h)^r$ **if and only if** all partial derivatives in $z$ of order $< r$ vanish along the affine line $\ell_h(\tau) := \{z : \tau_{hi} + z_h + z_i = 0 \;\forall i \ne h\}$ — equivalently (since $F$ is independent of $z_N$), all transverse $Z$-derivatives of order $0 \le j \le r - 1 = q - 2$ vanish identically along the 1-dimensional affine line $\bar{\ell}_h(\tau) \subset \mathbb{K}^{N - 1}$ in $Z$-space!

   Consider an ansatz $P(X, Z; \tau) = \sum_{|S| = 2q} c_S(\tau) B_S(X, Z)$ with unknowns $c_S(\tau) \in \mathbb{K}$. For each site $h \in \{1, \dots, N\}$ and each transverse jet order $0 \le j \le q - 2$:
   - there are $\binom{(N - 2) + j - 1}{j} = \binom{N - 3 + j}{j}$ transverse derivatives of order $j$ in the $N - 2$ coordinates transverse to $\bar{\ell}_h(\tau)$;
   - applying a $j$-th $Z$-derivative reduces the degree in the single affine line parameter $s$ to at most $q - j$ (at most $q - j + 1$ coefficients in $s$);
   - each coefficient is a homogeneous polynomial of degree $q$ in $X_1, \dots, X_{N-1}$, having $\binom{N + q - 2}{q}$ monomials.

   Summing over $j = 0, \dots, q - 2$ and all $N$ sites gives at most $C(N, q)$ homogeneous $\mathbb{K}$-linear equations (eq. (39)) on the $\binom{N - 1}{2q}$ unknowns $\{c_S\}$. Since $\binom{N - 1}{2q} = \frac{N^{2q}}{(2q)!} + O_q(N^{2q - 1})$ while $C(N, q) = \frac{3}{q! (q - 2)!} N^{2q - 1} + O_q(N^{2q - 2})$, whenever $\binom{N - 1}{2q} > C(N, q)$ there exists a nonzero solution $P(X, Z; \tau)$ over $\mathbb{K} = \mathbb{Q}(\tau)$.

4. **Clearing $\tau$-denominators, $S_N$-symmetrization, and homogeneous extraction:**
   Multiply $P(X, Z; \tau)$ by a nonzero common denominator $D(\tau) \in \mathbb{Q}[\tau]$ of $\{c_S(\tau)\}$ and substitute $X_i = x_i - x_N$, $Z_i = z_i(y) - z_N(y)$, $\tau = \tau(y)$ to obtain a nonzero polynomial $F_0(x, y) \in \mathbb{Q}[x, y]$ of $x$-degree $q$ satisfying (25), (26), and (33) (note multiplying by $D(\tau(y))$ preserves $\mathcal{U} = 0$, $D_\varnothing = 0$, and $(y_{hi})^r$!).

   To enforce **$S_N$-invariance** (using $N \ge 5$): first note that for every non-identity permutation $\sigma \in S_N \setminus \{\mathrm{id}\}$, there exists $u \in [N]$ with $\sigma(u) \ne u$; since $N \ge 5$, choose three distinct vertices $\{a, b, c\} \subseteq [N] \setminus \{u, \sigma(u)\}$. The alternating 4-cycle $\tau_{uabc} := e_{ua} - e_{ab} + e_{bc} - e_{cu} \in (\operatorname{im} A)^\perp$ has edge support on $\{u, a, b, c\}$, whereas $\sigma \cdot \tau_{uabc}$ is incident to $\sigma(u) \notin \{u, a, b, c\}$, so $\sigma \cdot \tau_{uabc} \ne \tau_{uabc}$. Thus the fixed locus $\operatorname{Fix}_{(\operatorname{im} A)^\perp}(\sigma)$ is a proper linear subspace of $(\operatorname{im} A)^\perp$ for every $\sigma \ne \mathrm{id}$. Because $F_0 \ne 0$, pick $(x^*, y^*) \in \mathbb{Q}^N \times \mathbb{Q}^{\binom{N}{2}}$ such that $F_0(x^*, y^*) \ne 0$ and $\tau^* := \tau(y^*) \notin \bigcup_{\sigma \ne \mathrm{id}} \operatorname{Fix}(\sigma)$, so the $N!$ points $\{\sigma \cdot \tau^* : \sigma \in S_N\}$ are pairwise distinct! By multivariate Lagrange interpolation, pick a polynomial $Q(\tau) \in \mathbb{Q}[\tau]$ satisfying $Q(\tau^*) = 1$ and $Q(\sigma \cdot \tau^*) = 0$ for all $\sigma \in S_N \setminus \{\mathrm{id}\}$. Define
   $$
   F_{\mathrm{sym}}(x, y) := \sum_{\sigma \in S_N} \sigma \cdot \big(Q(\tau(y)) \, F_0(x, y)\big).
   $$
   Since (25), (26), and (33) are $S_N$-equivariant and preserved under multiplication by $Q(\tau(y))$, $F_{\mathrm{sym}}$ is $S_N$-invariant, homogeneous of $x$-degree $q$, satisfies (25)+(26)+(33), and obeys $F_{\mathrm{sym}}(x^*, y^*) = F_0(x^*, y^*) \ne 0$. Finally, decomposing $F_{\mathrm{sym}} = \sum_{p \ge 1} F_{\mathrm{sym}, p}$ into homogeneous $y$-degree components preserves (25), (26), $S_N$-invariance, and the homogeneous ideal (33); any nonzero component $F := F_{\mathrm{sym}, p}$ satisfies (25), (26), (33), and hence `(MU)`, `(H2)`, `(OFA)`, and `(TD)`. $\square$

---

### Exact Computational Verification & Sharpness Table (`exp41`, `exp42`)

All finite computations were performed in exact modular arithmetic modulo the Mersenne prime $2^{61} - 1$ (and over $\mathbb{Z}$ for closed-form polynomial identities) using independent pseudorandom symmetric $y^0$ witnesses:

| System / Regime | Exact Bound Proved Here | Analytic Upper Bound (`eq. (38)` / Full $\mathcal{K}_q$) | Exact Observed Onset (`exp41`, `exp42`) |
|---|---|---|---|
| $N \le 2d$ (all $d \ge 1$, `(H2)` alone) | $F = 0$ unconditionally | — | Verified $d = 1, 2, 3$ (`rank == C(N, d+1)`) |
| $d = 1, N = 3$ | $F = 0$ for $\max r_h \ge 1$ | — | Verified exact |
| $d = 1, N = 4$ (global vs `exp17`) | $q \ge 4r$ (**sharp** via $\prod L_h^r$) | — | Global `nullity=0` for $q < 4r$, `1` at $(r,q,p)=(1,4,4)$; `exp17` $Q_1^2$ fails $\mathcal{U}$ (240 terms) |
| $d = 2, N = 5$ | $q \ge 5r$ (**sharp** via $\prod L_h^r$) | — | $L_0 \cdots L_4 \ne 0$ verified (`U=D_v=H_v=0`) |
| $d = 1, N = 5$ | $q \ge 3r$ (slice sharp!) | — | Slice: $r=1,q=3 \to \text{nullity } 2$ (sym) vs $0$ (asym); **Global $\mathcal{K}_q(5)$ at $r=1$**: $q \le 3 \to 0$, $q=4 \to 30$ |
| $d = 2, N = 6..9$; $d = 3, N = 7..10$ | Spanning $k_{\min}$: $(k-1)q \ge kr$ | — | Exact annihilator dim matches $\max(0, h_d(N-k)-k)$ at every tested $(d, N, k)$ |
| $d = 1, q = 2, r = 1$ (large-$N$ falsifier) | $N \le 3$ by (36); slice kills $N \le 7$ | $N = 45$ (eq. 38) / $N = 18$ (full $\mathcal{K}_2$) | Slice opens at $N = 8$ (`nullity=4`); **Global $\mathcal{K}_2(N)$**: $N \le 7 \to 0$, **$N = 8 \to 1$** (sym only! multiaffine `{21,70,70}`, OFA verified), **$N = 9 \to 0$**, **$N = 10 \to 16$** |
| $d = 1, q = 3, r = 2$ (large-$N$ falsifier) | $N \le 5$ by (36); slice kills $N \le 16$ | $N = 380$ (eq. 38) / $N = 69$ (full $\mathcal{K}_3$) | Slice `nullity=0` for $5 \le N \le 16$, opens at **$N = 17$** (`nullity=34`); Global $\mathcal{K}_3(N)$ `0` for $N=5,6,7$ |
| $d = 1, q = 4, r = 3$ (first real Box 2A $q=r+1$) | $N \le 7$ by (36) | $N = 2558$ (eq. 38) / $N = 174$ (full $\mathcal{K}_4$) | Confirms earlier $N = 10{,}000$ example (indeed $2558 < 10{,}000$) |

*(Notable structural discoveries from the sharpness table: (i) symmetry $y^0_{ij} = y^0_{ji}$ genuinely creates extra algebraic syzygies not present for generic asymmetric line arrangements — producing the 2-dimensional cubic pencil on the $N = 5$ slice at $r = 1, q = 3$, the 4-dimensional degree-5 family on the $N = 6$ slice at $r = 2, q = 5$, and the unique 1-dimensional global $\mathcal{K}_2(8)$ solution at $N = 8, q = 2, r = 1$ which disappears at $N = 9$; (ii) nevertheless, fixed-$x$ slice solutions do not always lift to fixed-$x$-degree global polynomials over $\mathbb{Q}(\tau)$, as demonstrated by $N = 5, r = 1, q = 3$, where slice nullity is $2$ yet global $\mathcal{K}_3(5)$ nullity is $0$!)*
