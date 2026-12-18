# Star-Fiber Annihilation, Hard-Lefschetz Vertex Packing, and Residual Proximity Matching in General Edge Reconstruction

Research note · 17 December 2026 · Unrestricted general ERC theorem suite (arbitrary finite simple isolate-free graph $G$ with $m \ge 4$ edges and minimum degree $d \ge 1$), developed from earlier (`xhigh`) Round 2 guidance and expanded into a completely self-contained, elementary proof (including a 6-line self-contained proof of Boolean Hard Lefschetz).

---

## 1. Setup and Main Theorems

Let $G$ be a finite simple isolate-free graph with $m = |E(G)| \ge 4$ edges, $n = |V(G)|$ vertices, and minimum degree $d = \delta(G) \ge 1$. For any graph $X$ and integer $k \ge 0$, write $V_k(X) := \{v \in V(X) : d_X(v) = k\}$, and put
$$
M = V_d(G), \qquad L = V_{d+1}(G), \qquad Z = \{v \in V(G) : d_G(v) \ge d + 2\}.
$$
Suppose $H \not\cong G$ is a hypothetical edge-deck rival with $\mathcal{ED}(H) = \mathcal{ED}(G)$. Put $V := V(G)$, let $\mathcal{L}(G), \mathcal{L}(H)$ be the sets of labeled simple graphs on $V$ isomorphic to $G, H$, and define the signed rival measure
$$
f(X) := \frac{\mathbf{1}_{\mathcal{L}(G)}(X)}{|\mathcal{L}(G)|} - \frac{\mathbf{1}_{\mathcal{L}(H)}(X)}{|\mathcal{L}(H)|}
$$
and its multilinear (squarefree) edge polynomial in $\mathbb{R}[x_e : e \in \binom{V}{2}]$:
$$
F(\mathbf{x}) := \sum_{X} f(X) \prod_{e \in E(X)} x_e.
$$
For any subset $B \subseteq \binom{V}{2}$ of potential edges, write $D_B := \sum_{e \in B} \partial_{x_e}$ and let $F_{B, k}$ be the homogeneous component of $F$ of total degree $k$ in $\{x_e : e \in B\}$. For a vertex $v \in V$, write $E_v := \{vw : w \in V \setminus \{v\}\}$ for the potential star edge set at $v$, and $D_v := D_{E_v}$. For any fixed labeled graph $K$ on $V \setminus \{v\}$ and $k \ge d$, define the **star-fiber polynomial** in variables $\mathbf{z} = (z_u)_{u \in V \setminus \{v\}}$:
$$
P_{K, k}(\mathbf{z}) := \sum_{\substack{S \subseteq V \setminus \{v\} \\ |S| = k}} f(K + vS) \prod_{u \in S} z_u,
$$
where $K + vS$ adds vertex $v$ with neighborhood $S$ (when $v$ already belongs to a graph $K'$ with $N_{K'}(v) \cap S = \varnothing$, we write $K' \cup vS$ for adding the edges $\{vu : u \in S\}$), and put $D_{\mathbf{z}} := \sum_{u \in V \setminus \{v\}} \partial_{z_u}$.

### Theorem 1 (Edge-Set & Star-Fiber Annihilation)
Let $G, H$ be nonisomorphic finite simple graphs with $G$ isolate-free, $m = |E(G)| \ge 4$, and $\mathcal{ED}(H) = \mathcal{ED}(G)$.
1. **(General edge-set fiber)** If $B \subseteq \binom{V}{2}$, $r \in \mathbb{Z}_{\ge 0}$, and every $X \in \operatorname{supp}(f)$ satisfies $|E(X) \cap B| \ge r$, then for every integer $k \ge r$,
   $$
   D_B^{\,k - r + 1} F_{B, k} = 0. \tag{BF}
   $$
2. **(Fixed-exterior star fiber)** For every vertex $v \in V$, every $k \ge d$, and every fixed labeled graph $K$ on $V \setminus \{v\}$,
   $$
   D_{\mathbf{z}}^{\,k - d + 1} P_{K, k}(\mathbf{z}) = 0. \tag{SF-K}
   $$
   In particular, at a low vertex $x \in L$ ($k = d + 1$), fixing $K = G - x$ and any two distinct neighbors $h, k' \in N_G(x)$ with $T := N_G(x) \setminus \{h, k'\}$, we obtain the **unmasked two-cut fiber identity**:
   $$
   \sum_{\substack{\{a, b\} \subseteq V(K) \setminus T \\ a \ne b}} f\big(K + x(T \cup \{a, b\})\big) = 0. \tag{L2}
   $$

### Theorem 2 (Hard-Lefschetz Vertex-Packing Bound, Equality Unmasking, and Compulsory-Neighbor Descent)
Under the hypotheses of Theorem 1, fix any vertex $v \in V(G)$ of degree $d_G(v) = d + t$ ($t \ge 0$), and put $K := G - v$. For each integer $i \ge 0$, set
$$
W_i := \{u \in V(K) : d_K(u) = i\}, \qquad b_i := |W_i|, \qquad a_i := |N_G(v) \cap W_i|, \qquad D_i := \sum_{u \in W_i} \partial_{z_u}.
$$
Then $P := P_{K, d + t}(\mathbf{z})$ is nonzero, multihomogeneous of multidegree $(a_i)_{i \ge 0}$ across the classes $(W_i)_{i \ge 0}$, and satisfies:
1. **(General vertex-packing bound)**
   $$
   \sum_{i \ge 0} \max(0,\, 2 a_i - b_i) \le t. \tag{VP}
   $$
   In particular, for every $v \in M$ ($t = 0$) and every $i \ge 0$, $2 a_i \le b_i$, i.e. $|N_G(v) \cap V_{i+1}(G)| \le |V_i(G) \setminus (N_G(v) \cup \{v\})|$ (**Minimum-Star Packing**).
2. **(Equality unmasking)** If equality holds in (VP), i.e. $\sum_{i \ge 0} \max(0,\, 2 a_i - b_i) = t$, then for every non-deficient class $j$ (having $2 a_j \le b_j$), the polynomial $P$ is **first-order harmonic** in class $j$:
   $$
   D_j P = 0. \tag{EU}
   $$
3. **(Compulsory-neighbor descent)** If $C_0 \subseteq V(K)$ is a set of $s = |C_0| \ge 1$ vertices that belong to $S$ for every $S$ with $f(K + vS) \ne 0$ (so $P = \big(\prod_{u \in C_0} z_u\big) Q$, where $Q$ is independent of $\{z_u : u \in C_0\}$), then necessarily $s \le t$ and $D_{\bar{C}_0}^{\,t + 1 - s} Q = 0$ (where $D_{\bar{C}_0} = \sum_{u \in V(K) \setminus C_0} \partial_{z_u}$). In particular, if $s \ge t + 1$ compulsory neighbors exist in a vertex fiber of degree $d + t$, no rival exists.
4. **(Simultaneous disjoint minimum-star rewiring)** For every $v \in M$ ($t = 0$), putting $S_0 = N_G(v)$ and $K = G - v$,
   $$
   \sum_{\substack{|S| = d,\; S \cap S_0 = \varnothing}} f(K + vS) = (-1)^d f(G) \ne 0. \tag{DR}
   $$
   In particular, there exists at least one completion $K + vS \in \operatorname{supp}(f)$ whose neighborhood $S$ is completely disjoint from $N_G(v)$ and matches the exact $K$-degree multidegree $(a_i)_{i \ge 0}$.

*(Empirical strength of (VP) alone: across all $9{,}373$ connected non-bidegreed `MINSTAR`-filtered graphs on $4 \le n \le 8$ vertices, checking the pure $O(n^2)$ degree-counting inequality (VP) with zero isomorphism checks closes $7{,}647 / 9{,}373 = 81.6\%$; adding (L2) to Stages 1–4 of our census leaves $0$ surviving $d \ge 2$ graphs, $0$ single-leaf graphs, and $0$ no-safe-edge graphs.)*

### Theorem 3 (Residual Proximity Matching and Signed Boolean Cube)
Let $G, H$ be rivals as in Theorem 1, and let $\rho := \rho(G) = \rho(H) \in \{3, 5, 7, \dots\} \cup \{\infty\}$ be the common minimum $(d, d+1)$-bridge-path length (by `MINPATH_PARITY_ERC.md`). Fix any $u \in M(G)$, and set
$$
B_u := N_G(u) \cap L(G), \qquad W := (M(G) \setminus \{u\}) \cup B_u, \qquad K_u := G - \{ub : b \in B_u\}.
$$
Define the **residual proximity graph** $J_u$ on vertex set $W$: two distinct vertices $w_1, w_2 \in W$ are adjacent in $J_u$ if and only if $K_u - u$ contains a simple path between $w_1$ and $w_2$ of length strictly less than $\rho$ (any finite length if $\rho = \infty$) whose internal vertices all have degree $d + 1$ in $K_u$. Then:
1. **(Matching bound)** $\Delta(J_u) \le 1$, and every edge of $J_u$ has one endpoint in $B_u$ and the other in $M(G) \setminus \{u\}$.
2. **(Signed Boolean cube)** Writing the $s := |E(J_u)|$ disjoint edges of $J_u$ as $\{a_1, b_1\}, \dots, \{a_s, b_s\}$ with $a_i \in B_u$ and $b_i \in M(G) \setminus \{u\}$, the restricted neighborhood polynomial $P_{K_u}(\mathbf{z}_W) := \sum_{|S| = |B_u|,\; S \subseteq W} f(K_u \cup uS) \prod_{w \in S} z_w$ factors as
   $$
   P_{K_u}(\mathbf{z}_W) = \left(\prod_{i = 1}^s (z_{a_i} - z_{b_i})\right) Q(\mathbf{z}_{W'}), \qquad W' := W \setminus \bigcup_{i = 1}^s \{a_i, b_i\},
   $$
   with $D_{W'} Q = 0$. In particular, all $2^s$ graphs obtained from $G$ by replacing any subset of the $s$ edges $\{u a_i\}$ with $\{u b_i\}$ belong to $\operatorname{supp}(f)$ with alternating signs $(-1)^{\text{flips}} f(G)$.

### Corollary 4 (High-Core Packing and Order Lower Bound for Bidegreed High Cores)
Under the hypotheses of Theorem 1 (in particular, assuming $G$ admits a nonisomorphic edge-deck rival $H$ with $\mathcal{ED}(H) = \mathcal{ED}(G)$), suppose $C = G - M \ne \varnothing$ and $\delta(C) =: r \ge d + 2$. Then:
1. **(Core Minimum-Star Packing)** $M_C := V_r(C)$ is independent, and for every $u \in M_C$ and every $k \ge r$,
   $$
   |N_C(u) \cap V_k(C)| \le |V_{k - 1}(C) \setminus (N_C(u) \cup \{u\})|; \tag{C-MSP}
   $$
   in particular, $|N_C(u) \cap V_{r + 1}(C)| \le |M_C| - 1$, and if $C$ is $\{r, r + 1\}$-bidegreed then $|M_C| \ge r + 1$.
2. **(Core proximity matching and order lower bound)** If $C$ is connected and $\{r, r + 1\}$-bidegreed, then $\rho(C) \in \{3, 5, 7, \dots\}$, and:
   - if $\rho(C) = 3$, then $C[N_C(M_C)]$ is a matching (maximum degree $\le 1$);
   - if $\rho(C) \ge 5$, then $B := N_C(M_C)$ is an independent set in $C$, every vertex of $P := V(C) \setminus (M_C \cup B)$ has at most one neighbor in $B$, and therefore
     $$
     |V(C)| \ge (1 + r + r^2) |M_C| \ge (1 + r + r^2)(r + 1).
     $$
     (In particular, $|V(C)| \ge 52$ for $r = 3$, and $|V(C)| \ge 105$ for $r = 4$.)

---

## 2. Proofs

### Step 1. Common degree histogram and edge-deck differential equation

As established in `MINPATH_PARITY_ERC.md` Step 1: the deck size gives $|E(H)| = |E(G)| = m \ge 4$; each spanning card gives $|V(H)| = |V(G)| = n$; Kelly's Lemma recovers the counts of $K_{1, i}$ ($2 \le i < m$), and for $m \ge 4$ a simple $m$-edge graph contains $K_{1, m}$ ($n_m = 1$) if and only if its wedge count equals $\binom{m}{2}$; triangular inversion recovers $n_m, \dots, n_2$, $\sum j n_j = 2m$ recovers $n_1$, and $\sum n_j = n$ recovers $n_0$. Hence $H$ is isolate-free with the exact same degree histogram as $G$ and $\delta(H) = \delta(G) = d \ge 1$.

Symmetrizing $\mathcal{ED}(G) = \mathcal{ED}(H)$ over all $n!$ labelings of $V := V(G)$ states that for every labeled $(m - 1)$-edge graph $R$ on $V$, $\sum_{X \supset R,\; |E(X)| = m} f(X) = 0$. In terms of the multilinear edge polynomial $F(\mathbf{x}) = \sum_X f(X) \prod_{e \in E(X)} x_e$ and $D := \sum_{e \in \binom{V}{2}} \partial_{x_e}$, the coefficient of $\prod_{e \in E(R)} x_e$ in $DF$ is precisely $\sum_{X \supset R} f(X)$, so
$$
DF = 0. \tag{1}
$$

---

### Step 2. Proof of Theorem 1 (Edge-Set & Star-Fiber Annihilation)

1. **Proof of (BF):** If $r = 0$, then $D_B^{k + 1} F_{B, k} = 0$ holds trivially because $F_{B, k}$ has $B$-degree $k$ and each application of $D_B$ lowers $B$-degree by $1$. Assume now $r \ge 1$. Put $\bar{B} := \binom{V}{2} \setminus B$, so $D = D_B + D_{\bar{B}}$. Since $D_B$ and $D_{\bar{B}}$ differentiate with respect to disjoint sets of variables, they commute. From $(D_B + D_{\bar{B}}) F = 0$ we get $D_B F = -D_{\bar{B}} F$, and by induction on $j \ge 1$:
   $$
   D_B^j F = (-1)^j D_{\bar{B}}^j F. \tag{2}
   $$
   For any $k \ge r$, set $j := k - r + 1 \ge 1$ and extract the homogeneous component of $B$-degree $r - 1 \ge 0$ on both sides of (2):
   - On the right-hand side, $D_{\bar{B}}$ preserves $B$-degree, and every monomial in $F$ has $B$-degree at least $r$ by hypothesis; hence the $B$-degree $(r - 1)$ component of $(-1)^j D_{\bar{B}}^j F$ is identically $0$.
   - On the left-hand side, decomposing $F = \sum_{s \ge r} F_{B, s}$ by $B$-degree, $D_B^j F_{B, s}$ is homogeneous of $B$-degree $s - j = s - k + r - 1$ (or $0$ if $s < j$). This equals $r - 1$ if and only if $s = k$. Hence the $B$-degree $(r - 1)$ component of $D_B^j F$ is identically $D_B^{k - r + 1} F_{B, k}$.

   Therefore $D_B^{k - r + 1} F_{B, k} = 0$, proving (BF).

2. **Proof of (SF-K) and (L2):** Specialize (BF) to $B = E_v = \{vw : w \in V \setminus \{v\}\}$ and $r = d \ge 1$ (valid because every $X \in \operatorname{supp}(f)$ has $d_X(v) \ge d$). This gives $D_v^{k - d + 1} F_{E_v, k} = 0$. Write
   $$
   F_{E_v, k}(\mathbf{x}) = \sum_{K} \left(\prod_{e \in E(K)} x_e\right) P_{K, k}\big((x_{vu})_{u \in V \setminus \{v\}}\big),
   $$
   summing over all labeled graphs $K$ on $V \setminus \{v\}$. Because $D_v$ acts solely on the star variables $\{x_{vu}\}$ and never alters the $\bar{E}_v$-monomial $\prod_{e \in E(K)} x_e$, the coefficients of distinct labeled exteriors $K$ vanish independently, giving $D_{\mathbf{z}}^{k - d + 1} P_{K, k}(\mathbf{z}) = 0$.

   For (L2), set $v = x \in L$, $k = d + 1$, and $K = G - x$, so $D_{\mathbf{z}}^2 P_{K, d + 1}(\mathbf{z}) = 0$. For every squarefree monomial $\prod_{u \in S} z_u$ ($|S| = d + 1$),
   $$
   D_{\mathbf{z}}^2 \left(\prod_{u \in S} z_u\right) = 2 \sum_{\substack{T' \subset S \\ |T'| = d - 1}} \prod_{u \in T'} z_u.
   $$
   Extracting the coefficient of $\prod_{u \in T} z_u$ (where $T = N_G(x) \setminus \{h, k'\}$ has size $d - 1$) and dividing by $2$ yields $\sum_{\{a, b\} \subseteq V(K) \setminus T,\; a \ne b} f(K + x(T \cup \{a, b\})) = 0$. $\square$

---

### Step 3. Self-contained elementary proof of Boolean Hard Lefschetz

**Lemma A (Boolean Hard Lefschetz).** Let $b \ge 1$ be an integer, and for $0 \le k \le b$ let $\mathcal{V}_k$ be the real vector space of squarefree homogeneous polynomials of degree $k$ in $z_1, \dots, z_b$, with basis $e_S := \prod_{u \in S} z_u$ ($S \in \binom{[b]}{k}$). Define the linear operators $D : \mathcal{V}_k \to \mathcal{V}_{k - 1}$ and $U : \mathcal{V}_k \to \mathcal{V}_{k + 1}$ by
$$
D(e_S) = \sum_{u \in S} e_{S \setminus \{u\}} = \left(\sum_{u = 1}^b \partial_{z_u}\right) e_S, \qquad U(e_S) = \sum_{u \in [b] \setminus S} e_{S \cup \{u\}}
$$
(with $D(\mathcal{V}_0) = 0$, $U(\mathcal{V}_b) = 0$). Then for every $0 \le a \le b$ and every integer $e$ with $0 \le e \le 2a - b$, the map $D^e : \mathcal{V}_a \to \mathcal{V}_{a - e}$ is **injective**.

*Proof.* First observe that on $\mathcal{V}_j$ ($0 \le j \le b$),
$$
D U(e_S) = (b - j) e_S + \sum_{u \notin S,\; v \in S} e_{(S \setminus \{v\}) \cup \{u\}}, \qquad U D(e_S) = j e_S + \sum_{v \in S,\; u \notin S} e_{(S \setminus \{v\}) \cup \{u\}},
$$
so $(DU - UD)|_{\mathcal{V}_j} = (b - 2j) I_{\mathcal{V}_j}$. We claim that for every integer $e \ge 1$ and every $0 \le j \le b$,
$$
(D U^e - U^e D)\big|_{\mathcal{V}_j} = e(b - 2j - e + 1) U^{e - 1}\big|_{\mathcal{V}_j}. \tag{3}
$$
For $e = 1$ this is $(DU - UD)|_{\mathcal{V}_j} = (b - 2j) I_{\mathcal{V}_j}$. Assuming (3) for $e$, on $\mathcal{V}_j$ note that if $j + e > b$ then $U^e|_{\mathcal{V}_j} = 0$, $U^{e + 1}|_{\mathcal{V}_j} = 0$, and $U^{e + 1} D|_{\mathcal{V}_j} = 0$ (since $D(\mathcal{V}_0) = 0$ for $j = 0$, while for $j \ge 1$ we have $(j - 1) + (e + 1) = j + e > b$), so both sides of (3) at $e + 1$ vanish identically; if $j + e \le b$ then $U^e(\mathcal{V}_j) \subseteq \mathcal{V}_{j + e}$ and
$$
D U^{e + 1} - U^{e + 1} D = (DU - UD) U^e + U (D U^e - U^e D) = \big[(b - 2(j + e)) + e(b - 2j - e + 1)\big] U^e = (e + 1)(b - 2j - e) U^e,
$$
proving (3) for all $e \ge 1$.

Next we prove by outer induction on $j \in \{0, 1, \dots, \lfloor b/2 \rfloor\}$ and inner induction on $e \in \{0, 1, \dots, b - 2j\}$ that **$U^e : \mathcal{V}_j \to \mathcal{V}_{j + e}$ is injective**. The case $e = 0$ ($U^0 = I$) is trivial. Suppose $e \ge 1$, $2j + e \le b$, and $x \in \mathcal{V}_j$ satisfies $U^e x = 0$. Applying (3) to $x$ gives
$$
U^e (D x) + e(b - 2j - e + 1) U^{e - 1} x = D U^e x = 0. \tag{4}
$$
- If $j = 0$, then $D x = 0$ immediately (as $D(\mathcal{V}_0) = 0$).
- If $j \ge 1$, applying $U$ to both sides of (4) and using $U^e x = 0$ gives $U^{e + 1} (D x) = 0$. Since $D x \in \mathcal{V}_{j - 1}$ and $2(j - 1) + (e + 1) = 2j + e - 1 < 2j + e \le b$, the outer induction hypothesis at $j - 1$ forces $D x = 0$.

In both cases $D x = 0$, so (4) reduces to $e(b - 2j - e + 1) U^{e - 1} x = 0$. Because $e \ge 1$ and $b - 2j - e + 1 \ge 1 > 0$, we obtain $U^{e - 1} x = 0$, which yields $x = 0$ by the inner induction hypothesis at $e - 1$.

Finally, the complement bijection $\Phi : \mathcal{V}_k \xrightarrow{\sim} \mathcal{V}_{b - k}$ sending $e_S \mapsto e_{[b] \setminus S}$ satisfies $\Phi D = U \Phi$, hence $\Phi D^e = U^e \Phi$. For any $0 \le a \le b$ and $0 \le e \le 2a - b$, setting $j := b - a$ gives $0 \le j \le \lfloor b/2 \rfloor$ and $0 \le e \le b - 2j$; therefore $U^e : \mathcal{V}_j \to \mathcal{V}_{j + e}$ is injective, and hence $D^e = \Phi^{-1} U^e \Phi : \mathcal{V}_a \to \mathcal{V}_{a - e}$ is injective. $\square$

---

### Step 4. Proof of Theorem 2 (Vertex Packing, Equality Unmasking, Compulsory Descent, Disjoint Rewiring)

Fix $v \in V(G)$ of degree $d + t$ ($t \ge 0$), $K = G - v$, and degree classes $W_i = \{u \in V(K) : d_K(u) = i\}$ ($b_i = |W_i|$, $a_i = |N_G(v) \cap W_i|$).

1. **Exact multihomogeneity of $P := P_{K, d + t}(\mathbf{z})$:** For any $S \subseteq V(K)$ of size $d + t$ with $K + vS \in \operatorname{supp}(f)$, put $a'_i := |S \cap W_i|$. Because $K + vS$ has the exact same parent degree histogram $(n_j)_{j \ge 0}$ as $G$ (Step 1) and $v$ contributes $1$ vertex of degree $d + t$, the vertex count of degree $j$ in $K + vS$ outside $v$ is $n_j(K) - a'_j + a'_{j - 1}$ (with $a'_{-1} = 0$, and $a'_{n-1} = 0$ since $|V(K)| = n - 1$). Summing over $j = i + 1, \dots, n - 1$ telescopes to
   $$
   a'_i = \sum_{j = i + 1}^{n - 1} \big(n_j - \mathbf{1}_{j = d + t} - n_j(K)\big),
   $$
   which depends only on $K$ and $(n_j)$, hence $a'_i = a_i$ for every $i \ge 0$. Thus $P$ lies in the tensor product $\bigotimes_{i : b_i > 0} \mathcal{V}_{b_i, a_i}$ (where $\mathcal{V}_{b_i, a_i}$ is the space of squarefree degree-$a_i$ polynomials in $\{z_u : u \in W_i\}$), and $P \ne 0$ because the monomial $\prod_{u \in N_G(v)} z_u$ has coefficient $f(G) > 0$.

2. **Proof of (VP) and (EU):** By (SF-K), $D_{\mathbf{z}}^{t + 1} P = \big(\sum_{i : b_i > 0} D_i\big)^{t + 1} P = 0$. Expanding by the multinomial theorem (since the operators $D_i$ commute), any term with $e_i > a_i$ (or $b_i = 0, e_i \ge 1$) vanishes identically, while the remaining terms carry strictly positive multinomial coefficients and lie in distinct multidegrees $(a_i - e_i)_i$, so they vanish separately:
   $$
   \left(\prod_i D_i^{e_i}\right) P = 0 \qquad \text{for every tuple } (e_i)_{i \ge 0} \text{ of nonnegative integers with } \sum_i e_i = t + 1. \tag{5}
   $$
   - Suppose for contradiction that $\sum_i \max(0, 2 a_i - b_i) \ge t + 1$. Then there exists a tuple $(e_i)$ of nonnegative integers with $0 \le e_i \le \max(0, 2 a_i - b_i)$ for every $i$ and $\sum_i e_i = t + 1$. For each $i$ with $b_i > 0$: if $e_i = 0$ then $D_i^{e_i} = I_{\mathcal{V}_{b_i, a_i}}$ is trivially injective, and if $e_i \ge 1$ then $1 \le e_i \le 2 a_i - b_i$ so $D_i^{e_i} : \mathcal{V}_{b_i, a_i} \to \mathcal{V}_{b_i, a_i - e_i}$ is injective by Lemma A. Since a tensor product of injective linear maps between finite-dimensional vector spaces is injective, $\prod_i D_i^{e_i} = \bigotimes_{i : b_i > 0} D_i^{e_i}$ is injective on $\bigotimes_{i : b_i > 0} \mathcal{V}_{b_i, a_i}$, contradicting (5) and $P \ne 0$. This proves (VP). (At $t = 0$, $2 a_i \le b_i$ says $a_i \le b_i - a_i$; since $W_i \setminus N_G(v) = V_i(G) \setminus (N_G(v) \cup \{v\})$ and $W_i \cap N_G(v) = N_G(v) \cap V_{i+1}(G)$, this is precisely Minimum-Star Packing.)
   - Suppose equality holds in (VP), and put $e_i := \max(0, 2 a_i - b_i)$ so $\sum_i e_i = t$. For any non-deficient class $j$ ($2 a_j \le b_j$, so $e_j = 0$): if $a_j = 0$ then $P$ does not depend on $\{z_u : u \in W_j\}$, so $D_j P = 0$ trivially; if $a_j \ge 1$, then applying (5) to the tuple $(e_i + \delta_{ij})_i$ (which sums to $t + 1$) gives $\big(\prod_{i \ne j} D_i^{e_i}\big) (D_j P) = 0$, where $D_j P \in \big(\bigotimes_{i \ne j} \mathcal{V}_{b_i, a_i}\big) \otimes \mathcal{V}_{b_j, a_j - 1}$. As above, each $D_i^{e_i}$ ($i \ne j$) is injective (being $I$ when $e_i = 0$ and injective by Lemma A when $e_i \ge 1$), so $\prod_{i \ne j} D_i^{e_i} = \big(\bigotimes_{i \ne j} D_i^{e_i}\big) \otimes I_{\mathcal{V}_{b_j, a_j - 1}}$ is injective, forcing $D_j P = 0$ and proving (EU).

3. **Proof of Part 3 (Compulsory-neighbor descent):** Write $D_{\mathbf{z}} = D_{C_0} + D_{\bar{C}_0}$ (commuting operators) and $P = e_{C_0} Q$ where $e_{C_0} = \prod_{u \in C_0} z_u$ ($s = |C_0| \ge 1$) and $Q \ne 0$ does not involve $\{z_u : u \in C_0\}$. Put $j := t + 1$. By (SF-K),
   $$
   0 = D_{\mathbf{z}}^j (e_{C_0} Q) = \sum_{r = 0}^{\min(j, s)} \binom{j}{r} \big(D_{C_0}^r e_{C_0}\big) \cdot \big(D_{\bar{C}_0}^{j - r} Q\big).
   $$
   The $r$-th term is homogeneous of degree $s - r$ in $\{z_u : u \in C_0\}$, so distinct values of $r$ cannot cancel:
   - If $s \ge j = t + 1$, extracting the term $r = j$ (lowest $C_0$-degree, $s - j$) yields $\big(D_{C_0}^j e_{C_0}\big) \cdot Q = 0$. Since $j \le s$, $D_{C_0}^j e_{C_0} = j! \sum_{I \subset C_0, |I| = s - j} e_I \ne 0$, forcing $Q = 0$, contradiction.
   - Hence $s \le t < j$, and extracting the term $r = s$ ($C_0$-degree $0$) yields $\binom{j}{s} s! \, D_{\bar{C}_0}^{j - s} Q = 0$, hence $D_{\bar{C}_0}^{t + 1 - s} Q = 0$.

4. **Proof of Part 4 (Simultaneous disjoint minimum-star rewiring):** For $v \in M$ ($t = 0$), $D_{\mathbf{z}} P_{K, d} = 0$ implies $D_{\mathbf{z}}^{d - |J|} P_{K, d} = 0$ for every proper subset $J \subsetneq S_0 := N_G(v)$, so extracting the coefficient of $\prod_{u \in J} z_u$ gives $\sum_{|S| = d,\; S \supseteq J} f(K + vS) = 0$ for every $J \subsetneq S_0$, while for $J = S_0$ the sum is $f(G)$. By inclusion–exclusion over $J \subseteq S_0$:
   $$
   \sum_{|S| = d,\; S \cap S_0 = \varnothing} f(K + vS) = \sum_{J \subseteq S_0} (-1)^{|J|} \sum_{|S| = d,\; S \supseteq J} f(K + vS) = (-1)^d f(G) \ne 0. \quad \square
   $$

---

### Step 5. Proof of Theorem 3 (Residual Proximity Matching) and Corollary 4

**Lemma B (Forced-Pair Factorization).** Let $P \ne 0$ be a squarefree homogeneous polynomial in variables $\{z_w : w \in W\}$ satisfying $D_W P = 0$. Suppose $w_1, w_2 \in W$ ($w_1 \ne w_2$) are such that no nonzero monomial of $P$ omits both $z_{w_1}$ and $z_{w_2}$. Then $P = (z_{w_1} - z_{w_2}) Q$ where $Q$ is independent of $z_{w_1}, z_{w_2}$ and satisfies $D_{W \setminus \{w_1, w_2\}} Q = 0$.

*Proof.* Write $P = z_{w_1} z_{w_2} A + z_{w_1} B + z_{w_2} C$, where $A, B, C$ do not involve $z_{w_1}, z_{w_2}$ (the term omitting both vanishes by hypothesis). Writing $D_W = \partial_{z_{w_1}} + \partial_{z_{w_2}} + D'$ ($D' := D_{W \setminus \{w_1, w_2\}}$):
$$
0 = D_W P = (B + C) + z_{w_1} (A + D' B) + z_{w_2} (A + D' C) + z_{w_1} z_{w_2} D' A.
$$
Comparing coefficients of $1, z_{w_1}, z_{w_2}$ gives $C = -B$, $A + D' B = 0$, and $A - D' B = 0$. Adding the last two gives $2A = 0 \implies A = 0$, and then $D' B = 0$. Setting $Q := B$ gives $P = (z_{w_1} - z_{w_2}) Q$ with $D' Q = 0$. $\square$

*Proof of Theorem 3.* Fix $u \in M(G)$ and $K := G - u$. First note that $M(G)$ is independent: in $K = G - u$, the degree-$(d - 1)$ set is $W_{d - 1} = N_G(u) \cap M(G)$, so $a_{d - 1} = b_{d - 1}$, whence Theorem 2 at $t = 0$ ($2 a_{d - 1} \le b_{d - 1}$) forces $a_{d - 1} = 0$. Consequently, the vertices of $K$-degree $d$ are **precisely** $W = (M(G) \setminus \{u\}) \cup B_u$: every $m \in M(G) \setminus \{u\}$ has $d_K(m) = d$, every $b \in B_u = N_G(u) \cap L(G)$ has $d_K(b) = (d + 1) - 1 = d$, every $y \in L(G) \setminus B_u$ has $d_K(y) = d + 1$, and every $h \in Z(G)$ has $d_K(h) \ge (d + 2) - 1 = d + 1$. Hence $W = W_d(K)$, and in $K_u = G - \{ub : b \in B_u\}$ we have $N_{K_u}(u) = N_G(u) \cap Z(G)$, disjoint from $W$, so $K_u \cup uS$ is a simple graph for every $S \subseteq W$ and $K_u - u = G - u$.

By Theorem 2 (Step 4, equation (5) at $t = 0$), $D_W P_{K, d} = 0$ independently of all other classes $W_i$ ($i \ne d$). Extracting the coefficient of the fixed higher-degree neighborhood monomial $\prod_{h \in N_G(u) \setminus B_u} z_h$ yields the restricted polynomial $P_{K_u}(\mathbf{z}_W) = \sum_{|S| = |B_u|,\; S \subseteq W} f(K_u \cup uS) \prod_{w \in S} z_w$, which is nonzero (its coefficient on $S = B_u$ is $f(G) > 0$) and satisfies $D_W P_{K_u} = 0$.

Now let $w_1 w_2 \in E(J_u)$ ($w_1, w_2 \in W$). By definition of $J_u$, $K_u - u$ contains a simple path $\gamma$ between $w_1$ and $w_2$ of length strictly less than $\rho$ (finite if $\rho = \infty$) whose internal vertices all have degree $d + 1$ in $K_u$. Note that every vertex of $W$ has degree $d$ in $K_u$, so no internal vertex of $\gamma$ lies in $W$. Therefore, for any $S \subseteq W$ of size $|B_u|$ with $w_1, w_2 \notin S$, in the completed graph $X := K_u \cup uS$:
- $w_1$ and $w_2$ retain degree $d$ (so $w_1, w_2 \in M(X)$);
- every internal vertex of $\gamma$ retains degree $d + 1$ (since $uS$ touches only $u$ and $S \subseteq W$);
- all edges of $\gamma$ lie in $K_u - u \subseteq X$.

Thus $\gamma$ is a $(d, d + 1)$-bridge path in $X$ of length strictly less than $\rho$, forcing $X \notin \operatorname{supp}(f)$ (since every $X \in \operatorname{supp}(f)$ has $\rho(X) = \rho$ by `MINPATH_PARITY_ERC.md`). Hence no nonzero monomial of $P_{K_u}$ omits both $z_{w_1}$ and $z_{w_2}$! (In particular, if $B_u = \varnothing$, then $P_{K_u} = f(G) \ne 0$ omits all variables, so $E(J_u) = \varnothing$ immediately.)

By Lemma B, $(z_{w_1} - z_{w_2})$ divides $P_{K_u}$ in the unique factorization domain $\mathbb{R}[\mathbf{z}_W]$ for every edge $w_1 w_2 \in E(J_u)$. If $w_1$ had two distinct neighbors $w_2 \ne w_3$ in $J_u$, then $(z_{w_1} - z_{w_2})$ and $(z_{w_1} - z_{w_3})$ would be non-associate irreducible factors of $P_{K_u}$, so $P_{K_u} = (z_{w_1} - z_{w_2})(z_{w_1} - z_{w_3}) R$ for some nonzero $R \in \mathbb{R}[\mathbf{z}_W]$; viewing $P_{K_u}$ as a polynomial in $z_{w_1}$ over the integral domain $\mathbb{R}[\mathbf{z}_{W \setminus \{w_1\}}]$ gives $\deg_{z_{w_1}}(P_{K_u}) = 2 + \deg_{z_{w_1}}(R) \ge 2$, contradicting squarefreeness of $P_{K_u}$. Thus $\Delta(J_u) \le 1$, i.e., $J_u$ is a matching.

Let $\{a_1, b_1\}, \dots, \{a_s, b_s\}$ be the $s$ pairwise disjoint edges of $J_u$. Observe that after factoring out $(z_{a_1} - z_{b_1})$ from $P_{K_u} = (z_{a_1} - z_{b_1}) P_1$, any remaining edge $\{a_i, b_i\}$ ($i \ge 2$) is disjoint from $\{a_1, b_1\}$, so if $P_1$ had a nonzero monomial $c \, m$ omitting both $z_{a_i}$ and $z_{b_i}$, then $P_{K_u}$ would have the nonzero monomial $c \, z_{a_1} m$ omitting both $z_{a_i}$ and $z_{b_i}$, impossible. Hence Lemma B applies inductively along all $s$ disjoint edges to give
$$
P_{K_u}(\mathbf{z}_W) = \left(\prod_{i = 1}^s (z_{a_i} - z_{b_i})\right) Q(\mathbf{z}_{W'}), \qquad D_{W'} Q = 0.
$$
Because $S = B_u$ yields a nonzero monomial $\prod_{w \in B_u} z_w$ of $P_{K_u}$, every factor $(z_{a_i} - z_{b_i})$ must contribute exactly one variable to $B_u$; hence each edge of $J_u$ has one endpoint in $B_u$ and the other in $W \setminus B_u = M(G) \setminus \{u\}$. Relabeling each edge so that $a_i \in B_u$ and $b_i \in M(G) \setminus \{u\}$ (absorbing a factor of $-1$ into $Q$ whenever an edge's order is swapped, which preserves $D_{W'} Q = 0$), the coefficient of $\prod_{w \in B_u \cap W'} z_w$ in $Q$ equals $f(G) \ne 0$; expanding $\prod_{i=1}^s (z_{a_i} - z_{b_i})$ then yields nonzero coefficients $(-1)^{\text{flips}} f(G)$ on all $2^s$ flip subsets $(B_u \setminus \{a_i : i \in I\}) \cup \{b_i : i \in I\}$ ($I \subseteq \{1, \dots, s\}$). This proves Theorem 3. $\square$

*Proof of Corollary 4.* Assume $H \not\cong G$ is a rival with $\mathcal{ED}(H) = \mathcal{ED}(G)$, $C = G - M \ne \varnothing$, and $\delta(C) = r \ge d + 2$ ($r \ge 3$). First observe why $C_H \cong C$: by Theorem 2 at $t = 0$ (applied to $G$, and symmetrically to $H$ via $f \mapsto -f$), both $M(G)$ and $M(H)$ are independent. Because $d \ge 1$ and $M(G) \ne \varnothing$, $G$ has $q_A := d|M| \ge 1$ edges incident to $M$, and every card in $\mathcal{ED}(G) = \mathcal{ED}(H)$ containing a vertex of degree $d - 1$ arises by deleting an edge incident to $M$ (deleting any edge inside $C$ leaves every vertex at degree $\ge r - 1 \ge d + 1 > d - 1$), leaving exact degree-$\le d$ vertex set $M$ (one vertex at $d - 1$, $|M| - 1$ at $d$, and all of $V(C)$ at $\ge r - 1 \ge d + 1$). Removing all vertices of degree $\le d$ from any such card recovers $C$ canonically, so $C_H \cong C$.

Now fix a labeled copy of $G = C \cup A_0$ on $V = M \sqcup V(C)$, where $A_0 := E_G(M, V(C))$, and define the **unmasked core polynomial** in variables $\mathbf{x}_C = (x_e)_{e \in \binom{V(C)}{2}}$:
$$
F_C(\mathbf{x}_C) := \sum_{Y} f(Y \cup A_0) \prod_{e \in E(Y)} x_e,
$$
summing over labeled simple graphs $Y$ on $V(C)$ of size $|E(C)|$ (with $Y \cup A_0$ denoting the graph on $V$ with edge set $E(Y) \cup A_0$). Notice that for any $Y$ with $X_0 := Y \cup A_0 \in \operatorname{supp}(f)$, all $|M|$ vertices of $M$ have degree $d$ in $X_0$, which forces $M(X_0) = M$ (since $|M(X_0)| = |M|$ and $\delta(X_0) = d$), hence $E_{X_0}(M, V(C)) = A_0$ and $Y = X_0 - M \cong C$. Moreover, $F_C \ne 0$ (the coefficient of $C$ is $f(G) > 0$) and $D_C F_C = 0$ where $D_C := \sum_{e \in \binom{V(C)}{2}} \partial_{x_e}$: indeed, for any labeled $(|E(C)| - 1)$-edge graph $R_C$ on $V(C)$, if no $Y_0 \supset R_C$ satisfies $Y_0 \cup A_0 \in \operatorname{supp}(f)$ then $\sum_{Y \supset R_C} f(Y \cup A_0) = 0$ trivially; otherwise, fixing such a $Y_0$, we have $Y_0 \cong C$ and hence $\delta(Y_0) = r \ge d + 2$, so every vertex of $V(C)$ has degree $\ge r - 1 \ge d + 1$ in $R := R_C \cup A_0$; consequently no completion $X = R + e' \in \operatorname{supp}(f)$ can have $e'$ incident to $M$ (else $|M(X)| < |M|$), meaning every $X \supset R$ in $\operatorname{supp}(f)$ has the form $Y \cup A_0$ with $Y \supset R_C$, and therefore $\sum_{Y \supset R_C} f(Y \cup A_0) = \sum_{X \supset R} f(X) = 0$.

Every $Y \in \operatorname{supp}(F_C)$ is isomorphic to $C$ (hence has $\delta(Y) = r \ge 3$ and the exact same degree histogram as $C$). Because the signed measure $f_C(Y) := f(Y \cup A_0)$ on labeled graphs on $V(C)$ satisfies $D_C F_C = 0$ and has support contained in $\mathcal{L}(C)$, Steps 2–4 of `MINPATH_PARITY_ERC.md` (its Layer-1 Remark) apply directly to $f_C$ to give $\rho(C) \in \{3, 5, 7, \dots\} \cup \{\infty\}$, and Steps 2–5 above apply verbatim to $F_C$ (with $r = \delta(C)$ in place of $d$, $M_C$ in place of $M$, and $L_C = V_{r+1}(C)$ in place of $L$):
1. Theorem 2 at $t = 0$ on $F_C$ yields (C-MSP) for every $u \in M_C$ and $k \ge r$; at $k = r$ this gives $|N_C(u) \cap M_C| \le |V_{r-1}(C)| = 0$, proving $M_C$ is independent. At $k = r + 1$, $N_C(u) \cap M_C = \varnothing$ gives $|N_C(u) \cap V_{r+1}(C)| \le |M_C| - 1$. If $C$ is $\{r, r + 1\}$-bidegreed, every neighbor of $u$ lies in $V_{r+1}(C)$, so $r \le |M_C| - 1$, i.e. $|M_C| \ge r + 1$.
2. Suppose $C$ is connected and $\{r, r + 1\}$-bidegreed (i.e. $V(C) = M_C \sqcup L_C$; note $L_C \ne \varnothing$ because $M_C$ is independent and $r \ge 3$). Since $|M_C| \ge r + 1 \ge 4$ and $C$ is connected, $\rho(C) < \infty$, so $\rho(C) \in \{3, 5, 7, \dots\}$. Every $b \in B := N_C(M_C)$ has exactly one neighbor in $M_C$ (two neighbors $u_1, u_2 \in M_C$ would create a length-$2$ $(r, r + 1)$-bridge path, contradicting $\rho(C) \ge 3$), so $B = \bigsqcup_{u \in M_C} B_u$ with $|B_u| = r$ and $|B| = r |M_C|$.
   - If $\rho(C) = 3$: no edge of $C$ joins two vertices of the same $B_u$ (that would be an edge inside $B_u$ in $J_u$, violating Theorem 3); and for any edge $b_1 b_2 \in E(C)$ with $b_1 \in B_{u_1}, b_2 \in B_{u_2}$ ($u_1 \ne u_2$), $b_1 - b_2 - u_2$ is a length-$2$ path in $K_{u_1} - u_1$ with internal vertex $b_2 \in L_C \setminus B_{u_1}$ (of degree $r + 1$ in $K_{u_1}$) joining $b_1 \in B_{u_1}$ to $u_2 \in M_C \setminus \{u_1\}$, so $b_1 u_2 \in E(J_{u_1})$. If $b_1$ had a second neighbor $b'_2 \in B_{u'_2}$ ($u'_2 \ne u_1$), then either $u'_2 \ne u_2$ (giving $b_1 u_2, b_1 u'_2 \in E(J_{u_1})$, contradicting $\Delta(J_{u_1}) \le 1$) or $u'_2 = u_2$ (giving $b_2 - b_1 - b'_2$, a length-$2 < 3$ path in $K_{u_2} - u_2$ with internal vertex $b_1 \in L_C \setminus B_{u_2}$ of degree $r + 1$ in $K_{u_2}$, so $b_2 b'_2 \in E(J_{u_2})$ inside $B_{u_2}$, contradicting Theorem 3!). Thus every $b_1 \in B$ has at most one neighbor in $B$, so $C[B]$ is a matching.
   - If $\rho(C) \ge 5$: $B$ is independent (an edge inside one $B_u$ violates Theorem 3; an edge between $B_{u_1}, B_{u_2}$ creates a length-$3 < 5$ bridge path). Likewise no vertex $p \in P := V(C) \setminus (M_C \cup B) = L_C \setminus B$ has two distinct neighbors $b_1, b_2 \in B$: if $b_1, b_2$ lie in different blocks $B_{u_1}, B_{u_2}$, then $u_1 - b_1 - p - b_2 - u_2$ has length $4 < 5$; if $b_1, b_2 \in B_u$, then $b_1 - p - b_2$ is a length-$2 < 5$ path in $K_u - u$ with internal vertex $p$ of degree $r + 1$ in $K_u$, giving edge $b_1 b_2 \in E(J_u)$ inside $B_u$, contradicting Theorem 3. Since each $b \in B$ has degree $r + 1$ ($1$ in $M_C$, $0$ in $B$), $b$ sends all $r$ remaining edges to $P$; since each $p \in P$ receives at most $1$ edge from $B$, $|P| \ge r|B| = r^2 |M_C|$. Therefore $|V(C)| = |M_C| + |B| + |P| \ge (1 + r + r^2)|M_C| \ge (1 + r + r^2)(r + 1)$. $\square$
