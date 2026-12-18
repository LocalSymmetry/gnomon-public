# Intrinsic Boundary Classification and Enlarged-Row Operator Closure in Zero-Floor Box 2A

Research note · 17 December 2026 · Structural classification of the $r = d + 2$ intrinsic zero-floor Box 2A boundary (for $d \ge 2$, allowing arbitrary nonpure low star forests and Type I/II centers) and complete completion-recognition proof of the enlarged-row operator system $(U, S, J)$, developed from earlier (`xhigh`) Round 3 guidance and corrected on the pure-neighbor masked completion $G - yh + m_0 h$.

---

## 1. Setup and Main Theorems

Let $G$ be a finite simple isolate-free graph on $V := V(G)$ with $m = |E(G)| \ge 4$ edges and minimum degree $d = \delta(G) \ge 1$, with vertex partition $M = V_d(G)$, $L = V_{d+1}(G)$, $Z = \{v \in V : d_G(v) \ge d + 2\}$, core $C = G - M$, $q = |M|$, pure low set $P = \{x \in L : N_G(x) \subseteq Z\}$, and nonpure low set $N_L = L \setminus P$.

Throughout, assume $G$ lies in the **intrinsic zero-floor Box 2A regime**:
1. $M$ and $Z$ are independent (no $M$–$M$ edges and no safe edges);
2. there are **zero floor edges** ($E(M, L) = \varnothing$);
3. every high vertex $z \in Z$ has core degree **$d_C(z) \ge d + 2$** (intrinsic high/low separation: $L = V_{d+1}(C)$ and $Z = V_{\ge d+2}(C)$).

Suppose $G$ admits a nonisomorphic edge-deck rival $H$ with $\mathcal{ED}(H) = \mathcal{ED}(G)$, and let $f(X) := \frac{\mathbf{1}_{\mathcal{L}(G)}(X)}{|\mathcal{L}(G)|} - \frac{\mathbf{1}_{\mathcal{L}(H)}(X)}{|\mathcal{L}(H)|}$ on labeled simple graphs on $V$ (where $\mathcal{L}(G), \mathcal{L}(H)$ denote the sets of labeled copies of $G, H$ on $V$, as in `BOX2A_OPERATOR_CLOSURE.md`). By `BOX2A_OPERATOR_CLOSURE.md` §2 and Theorem 1, $C_H \cong C$, every $X \in \operatorname{supp}(f)$ satisfies (1)–(3) with the same partition sizes $(q, |L|, |Z|)$ and pure count $|P|$, and $X[L(X)]$ is a **star forest** (disjoint union of isolated vertices and stars $K_{1, a}$). Call a vertex $h \in Z$ an **unloaded boundary site** if $d_C(h) = d_G(h) = d + 2$ (so $N_G(h) \cap M = \varnothing$ and $N_G(h) \subseteq L$). Call a low vertex $w \in L$ a **Type I center** if $d_{G[L]}(w) = d + 1$ (zero high neighbors), and a **Type II center** if $d_{G[L]}(w) = d$ and $|N_G(w) \cap Z| = 1$ *(noting that at $d = 1$, $d_{G[L]}(w) = 1$ includes endpoints of isolated $K_2$ components of $G[L]$ rather than only star centers of degree $\ge 2$)*.

### Theorem 1 (Intrinsic Nonpure Endpoint Forcing & No Nontrivial-Star Leaf at Boundary — All $d \ge 1$)
Assume $G$ satisfies (1)–(3) for **all $d \ge 1$** and admits a nonisomorphic edge-deck rival $H$, and let $h \in Z$ be an unloaded boundary site ($d_C(h) = d_G(h) = d + 2$).
1. **(Unmasked nonpure boundary cuts)** For every **nonpure** neighbor $x \in N_G(h) \cap N_L$, every nontrivial completion $G' = (G - xh) + e' \in \operatorname{supp}(f)$ ($e' \ne xh$) restores $x$ to degree $d + 1$:
   $$
   G' = G - xh + xw \qquad (w \in L \setminus \{x\},\; N_G(w) \cap Z \subseteq \{h\}).
   $$
   In particular, $M(G') = M$, $h$ is demoted to $L(G')$, $w$ is promoted to $Z(G')$, and $w$ is either a Type I center or a Type II center with $N_G(w) \cap Z = \{h\}$ *(at $d = 1$, a $K_2$-endpoint or $P_3$-center with $N_G(w) \cap Z \subseteq \{h\}$)*.
2. **(No nontrivial-star leaf at an unloaded boundary site)** No neighbor $x \in N_G(h)$ is a leaf of a low star $K_{1, a}$ in $G[L]$ with $a \ge 2$ leaves.

### Theorem 2 (Intrinsic Boundary Structure & Compulsory Type I Closure — $d \ge 2$)
Assume $G$ satisfies (1)–(3) with **$d \ge 2$** and admits a nonisomorphic edge-deck rival $H$, and let $h \in Z$ be an unloaded boundary site ($d_C(h) = d_G(h) = d + 2$). Then every nonpure neighbor of $h$ is either a vertex of an isolated $K_2$ component of $G[L]$ or a low-star center ($d_{G[L]}(w) \ge 2$), and **exactly one** of the following four local configurations holds at $h$:
- **(Pure)** $N_G(h) \subseteq P$ (zero nonpure neighbors);
- **(Single-$K_2$)** $N_G(h) = \{x\} \sqcup P_h$ ($|P_h| = d + 1$), where $x$ belongs to an isolated $K_2$ component of $G[L]$ (no other vertex of $N_G(h)$ is nonpure);
- **(Single-Center)** $N_G(h) = \{w\} \sqcup P_h$ ($|P_h| = d + 1$), where $w$ is a low-star center ($d_{G[L]}(w) \ge 2$);
- **(Double-Type-II)** $N_G(h) = \{w_1, w_2\} \sqcup P_h$ ($|P_h| = d$), where **both** $w_1$ and $w_2$ are Type II centers with $N_G(w_1) \cap Z = N_G(w_2) \cap Z = \{h\}$.

Moreover:
1. In both the **(Single-$K_2$)** and **(Single-Center)** configurations, $G$ **must contain a Type I center** ($w' \in L$ with $d_{G[L]}(w') = d + 1$). *(Consequently, any graph satisfying (1)–(3) with $d \ge 2$ that has no Type I centers and an unloaded boundary site of nonpure-neighbor count $1$ is unconditionally edge-reconstructible.)*
2. If $G$ has **neither Type I nor Type II centers** (in particular whenever $\Delta(G[L]) \le d - 1$, or whenever every low star center has $\ge 2$ high neighbors), then **every** unloaded boundary site $h \in Z$ satisfies $N_G(h) \subseteq P$ (all neighbors pure).

### Theorem 3 (Enlarged-Row Operator System $(U, S, J)$ — All $d \ge 2$)
Assume $G$ satisfies (1)–(3) with **$d \ge 2$** and admits a nonisomorphic edge-deck rival $H$. Fix a labeled copy of $G$ on $V$ and partition $V = U_0 \sqcup S_0$, where
$$
U_0 := M \cup P \cup \big\{x \in L : x \text{ is a leaf of a low star } K_{1, a} \text{ in } G[L] \text{ with } a \ge 2\big\}, \qquad S_0 := V \setminus U_0
$$
(so $U_0$ is independent, every vertex of $U_0$ has degree $d$ or $d + 1$ in $G$, and $S_0$ consists of $Z$, all centers of low stars with $\ge 2$ leaves, and both endpoints of every isolated $K_2$ component of $G[L]$). Put $M_0 := M \subseteq U_0$, $U_L := U_0 \setminus M_0$ ($s_U := |U_L|$), and freeze the induced site graph $J := G[S_0]$. Assume further that **no vertex $s \in S_0$ has $d_J(s) = d$** *(automatic whenever $\Delta(J) \le d - 1$, in particular whenever $J$ is edgeless — i.e., $G$ has no isolated low $K_2$'s and every low star center is Type I — or whenever $G$ has at most $d - 1$ non-Type-I low centers and no isolated low $K_2$'s)*.

For any multiset $\alpha$ of $q$ $d$-subsets of $S_0$ and multiset $\beta$ of $s_U$ $(d + 1)$-subsets of $S_0$, let $X_{\alpha, \beta}^J$ denote a graph on $V$ extending $J$ with independent $U_0$, $M_0$-neighborhood multiset $\alpha$ in $S_0$, and $U_L$-neighborhood multiset $\beta$ in $S_0$, and write $(\alpha_G, \beta_G)$ for the neighborhood-multiset pair of our fixed labeled copy of $G$. Define the factorial-normalized enlarged-row polynomial
$$
\Phi_J(a, b) := \sum_{(\alpha, \beta)} \frac{f(X_{\alpha, \beta}^J)}{\prod_{A \in \binom{S_0}{d}} m_\alpha(A)! \, \prod_{B \in \binom{S_0}{d+1}} m_\beta(B)!} \prod_{A \in \alpha} a_A \prod_{B \in \beta} b_B.
$$
Then $\Phi_J$ is nonzero and satisfies **both**
$$
D_R \Phi_J = 0 \quad \forall\, R \in \binom{S_0}{d - 1}, \qquad E \Phi_J = 0, \tag{ER}
$$
where $D_R := \sum_{s \in S_0 \setminus R} \partial_{a_{R \cup \{s\}}}$ and $E := \sum_{B \in \binom{S_0}{d+1}} \big(\sum_{s \in B} a_{B \setminus \{s\}}\big) \partial_{b_B}$. Consequently:
1. **(Transfer of `(MU)`, `(H2)`, and `(OFA)`)** Every product $\mathcal{D}_{A_1} \cdots \mathcal{D}_{A_{q+1}} \Phi_J = 0$ ($A_i \in \binom{S_0}{d}$, $\mathcal{D}_A := \sum_{B \in \binom{S_0}{d+1},\; B \supset A} \partial_{b_B}$), every link operator $\mathcal{H}_R \Phi_J = 0$ ($R \in \binom{S_0}{d - 1}$, $\mathcal{H}_R := \sum_{B \in \binom{S_0}{d+1},\; B \supset R} \partial_{b_B}$), and Overlapping-Face Annihilation (`OVERLAPPING_FACE_ANNIHILATION_ERC.md` Theorem 2) hold on $\Phi_J$: for every site $s \in S_0$ with support-wide $b$-degree floor $r_s$, every integer $k \ge 1$, and every $A_1, \dots, A_k \in \binom{S_0}{d}$ with $s \in A_1 \cap \cdots \cap A_k$, $k > q - r_s \implies \mathcal{D}_{A_1} \cdots \mathcal{D}_{A_k} \Phi_J = 0$.
2. **(Immediate enlarged-row bounds)** Every site $s \in S_0$ has support-wide $b$-degree floor $r_s \ge \max(0,\, d + 1 - d_J(s))$; in particular, every isolated vertex $s$ of $J$ (including every **Type I center** and every high vertex not adjacent to any **non-Type-I low star center** or isolated low $K_2$) satisfies $r_s \ge d + 1$. Therefore:
   - if $J$ has at least one isolated vertex (in particular whenever $G$ contains a Type I center), then **$q \ge d + 1$**;
   - if **$J$ is edgeless** (so $d_J(s) = 0 \ne d$ holds automatically for all $s \in S_0$), then **$q \ge d + 2$** unconditionally, and for every Type I center $s$ and site $s' \in S_0 \setminus \{s\}$, $q \ge (d + 1) + c_{\mathcal{B}_U}(s, s')$ (where $c_{\mathcal{B}_U}(s, s') := \sum_{B \supseteq \{s, s'\}} m_{\beta_G}(B)$).

---

## 2. Proofs

Assume throughout that $H \not\cong G$ with $\mathcal{ED}(H) = \mathcal{ED}(G)$ and hypotheses (1)–(3) hold. As noted in §1, every $X \in \operatorname{supp}(f)$ satisfies (1)–(3) with $C(X) \cong C$, identical $(q, |L|, |Z|, |P|)$, and star-forest $X[L(X)]$.

---

### Step 1. Proof of Theorem 1 (All $d \ge 1$)

Let $h \in Z$ have $d_C(h) = d_G(h) = d + 2$ (so $N_G(h) \cap M = \varnothing$ and $N_G(h) \subseteq L$).

1. **Proof of Part 1 (Intrinsic nonpure endpoint forcing):**
   Let $x \in N_G(h) \cap N_L$ (so $N_G(x) \cap L \ne \varnothing$) and let $G' = (G - xh) + e' \in \operatorname{supp}(f)$ ($e' \ne xh$). In $R := G - xh$: $d_R(x) = d$, $d_R(h) = d + 1$, and every other vertex retains its $G$-degree. To restore the parent degree histogram, $e'$ must join a vertex $u \in M \cup \{x\}$ (degree $d$) to a vertex $w \in (L \setminus \{x\}) \cup \{h\}$ (degree $d + 1$).
   Suppose for contradiction that $u \ne x$, so $u = m_0 \in M$ and $x$ remains at degree $d$, entering $M(G')$. Because $E(M(G'), L(G')) = \varnothing$, every vertex of $N_G(x) \cap L \ne \varnothing$ must leave $L(G')$ in $G'$. Only the single endpoint $w$ of $e' = m_0 w$ rises from degree $d + 1$ to $d + 2$ (entering $Z(G')$), forcing **$N_G(x) \cap L = \{w\}$** (so $w \in L \setminus \{x\}$, $w \ne h$, and $xw \in E(G)$!).
   Now compute the core degree of $w$ in $C' := G' - M(G')$:
   - In $G$, $w \in L$ had $d_G(w) = d_C(w) = d + 1$ (since $E(M, L) = \varnothing$).
   - In $G' = G - xh + m_0 w$, we have $M(G') = (M \setminus \{m_0\}) \cup \{x\}$, $m_0 \in L(G') \subseteq V(C')$, and $N_{G'}(w) = N_G(w) \cup \{m_0\}$ (since $xh$ is not incident to $w$).
   - Since $x \in N_G(w)$ enters $M(G')$ while $m_0 \notin N_G(w)$ enters $V(C')$, we obtain
     $$
     d_{C'}(w) = \big|(N_G(w) \setminus \{x\}) \cup \{m_0\}\big| = (d + 1) - 1 + 1 = d + 1.
     $$
   Yet $w \in Z(G')$, contradicting intrinsic separation $d_{C'}(w) \ge d + 2$!

   Therefore $u = x$, so $e' = xw$ with $w \in L \setminus \{x\}$ ($w \ne h$ since $e' \ne xh$, and $xw \notin E(G)$). Consequently $M(G') = M$, $h \in L(G')$, and $Z(G') = (Z \setminus \{h\}) \cup \{w\}$. Because $Z(G')$ is independent, $w$ has no neighbor in $Z \setminus \{h\}$, so $N_G(w) \cap Z \subseteq \{h\}$. Since $E(M, L) = \varnothing$ and $d_G(w) = d + 1$, either $N_G(w) \cap Z = \varnothing$ ($w$ is a Type I center) or $N_G(w) \cap Z = \{h\}$ ($w$ is a Type II center).

2. **Proof of Part 2 (No nontrivial-star leaf at $h$):**
   Suppose for contradiction that $x \in N_G(h)$ is a leaf of a low star in $G[L]$ with center $w \in L$ having $d_{G[L]}(w) \ge 2$. Form $R := G - xw$ and pick an opposite completion $G' = R + e' \in \operatorname{supp}(f)$ ($e' \ne xw$, $G' \cong H$, which exists since $\sum_{X \supset R} f(X) = 0$ and $f(G) > 0$). In $R$, the degree-$d$ set is $M \cup \{x, w\}$ and all other vertices keep their $G$-degrees; to restore $|M(G')| = q$ and $|L(G')| = |L|$, $e'$ must join two distinct vertices of $M \cup \{x, w\}$, leaving $L \setminus \{x, w\} \subseteq L(G')$ and $Z(G') = Z$.
   Because $d_{G[L]}(w) \ge 2$, $w$ retains at least one neighbor in $L \setminus \{x, w\} \subseteq L(G')$, so zero floor forces $w \notin M(G')$, meaning $e'$ must be incident to $w$. Since $e' \ne xw$, the other endpoint of $e'$ lies in $M$, leaving **$x \in M(G')$**. Now $h \in Z(G')$ retains its total degree $d_{G'}(h) = d + 2$ while gaining minimum neighbor $x \in M(G')$, dropping its core degree to $d_{C'}(h) \le (d + 2) - 1 = d + 1$, contradicting intrinsic separation! $\square$

---

### Step 2. Proof of Theorem 2 ($d \ge 2$)

Assume $d \ge 2$ and let $h \in Z$ be an unloaded boundary site ($d_C(h) = d_G(h) = d + 2$). Since $G[L]$ is a star forest, every nonpure vertex in $L$ is either a leaf of a star with $\ge 2$ leaves, a vertex of an isolated $K_2$ component, or a center of a star with $\ge 2$ leaves. By Theorem 1.2, no neighbor of $h$ is a leaf of a star with $\ge 2$ leaves; hence every $x \in N_G(h) \cap N_L$ is either a vertex of an isolated $K_2$ or a star center ($d_{G[L]}(x) \ge 2$).

Suppose $N_G(h) \cap N_L \ne \varnothing$, pick any $x \in N_G(h) \cap N_L$, and take an opposite completion $G' = G - xh + xw \in \operatorname{supp}(f)$ (existing because $\sum_{X \supset G - xh} f(X) = 0$ and $f(G) > 0$, and forced into this unmasked form by Theorem 1.1, with $w \in L \setminus \{x\}$ either Type I or Type II with $N_G(w) \cap Z = \{h\}$). In $G'$:
- $L(G') = (L \setminus \{w\}) \cup \{h\}$ and $Z(G') = (Z \setminus \{h\}) \cup \{w\}$;
- $h \in L(G')$ has exact low-degree $|N_G(h) \setminus \{x, w\}| \ge (d + 2) - 2 = d \ge 2$ in $G'[L(G')]$, so **$h$ is a star center in the star forest $G'[L(G')]$**!
- Consequently, **every vertex $y \in N_G(h) \setminus \{x, w\}$ must have $G'[L(G')]$-degree $1$** (i.e. $y$ has **zero** neighbors in $L \setminus \{w\}$)!

Now inspect any second nonpure neighbor $y \in (N_G(h) \cap N_L) \setminus \{x\}$:
- **Case A ($y$ belongs to an isolated $K_2$ $\{y, c\}$ in $G[L]$):** Can $w \in \{y, c\}$? No! Every vertex of an isolated $K_2$ in $G[L]$ has $d_{G[L]} = 1$ and hence $|N_G(\cdot) \cap Z| = d \ge 2$, whereas $|N_G(w) \cap Z| \le 1$ by Theorem 1.1! Therefore $y, c \notin \{w\}$, so $y \in N_G(h) \setminus \{x, w\}$ retains its edge to $c \in L \setminus \{w\}$ in $G'[L(G')]$, contradicting that $y$ has zero neighbors in $L \setminus \{w\}$!
  - Applying this to both possible orders of any two nonpure neighbors of $h$: if $h$ has ANY isolated-$K_2$ neighbor $x_1$, then $h$ can have **no second nonpure neighbor** $x_2 \ne x_1$ (taking $x = x_2, y = x_1$ gives the contradiction!). This proves the **(Single-$K_2$)** case, and since $x_1$ is the unique nonpure neighbor of $h$, $h$ has no Type II center neighbor, so in $G' = G - x_1 h + x_1 w$, $w$ cannot be adjacent to $h$ and is therefore a **Type I center**!
- **Case B (every nonpure neighbor of $h$ is a star center, $d_{G[L]} \ge 2$):**
  - Every star center $y \in (N_G(h) \cap N_L) \setminus \{x\}$ has $d_{G[L]}(y) \ge 2$ neighbors in $L$ (none equal to $w$, since no two star centers are adjacent in the star forest $G[L]$!). Hence $y$ cannot lie in $N_G(h) \setminus \{x, w\}$, which forces **$y = w$**!!
  - Consequently, $|(N_G(h) \cap N_L) \setminus \{x\}| \le 1$, so $|N_G(h) \cap N_L| \in \{1, 2\}$!
  - If $|N_G(h) \cap N_L| = 1$ (say $\{w_1\}$, the **(Single-Center)** case): $h$ has no other nonpure neighbor, so $w \ne w_1$ is not adjacent to $h$ and must be a **Type I center**!
  - If $|N_G(h) \cap N_L| = 2$ (say $\{w_1, w_2\}$, the **(Double-Type-II)** case): taking $x = w_1$ forces $w = w_2$ (hence $w_2$ is a Type II center with $N_G(w_2) \cap Z = \{h\}$), and symmetrically taking $x = w_2$ forces $w = w_1$ (hence $w_1$ is also a Type II center with $N_G(w_1) \cap Z = \{h\}$)!

This proves the exact four-way classification and Parts 1–2 immediately (if $G$ has no Type I or Type II centers, then **(Single-$K_2$)** and **(Single-Center)** are ruled out by Part 1 and **(Double-Type-II)** is ruled out by absence of Type II centers, leaving **(Pure)** $N_G(h) \subseteq P$ for every unloaded boundary site $h$). $\square$

---

### Step 3. Proof of Theorem 3 (Enlarged-Row Operator System $(U, S, J)$, $d \ge 2$)

Fix a labeled copy of $G$ on $V = U_0 \sqcup S_0$ ($U_0 = M_0 \sqcup U_L$, $J = G[S_0]$), assuming $d_J(s) \ne d$ for every $s \in S_0$. Any two realizations of $X_{\alpha, \beta}^J$ differ by a permutation of $M_0$ and $U_L$ fixing $S_0$, so $f(X_{\alpha, \beta}^J)$ is well-defined by isomorphism invariance of $f$, and $\Phi_J \ne 0$ (since $f(G) > 0$).

**Key structural property of any $X := X_{\alpha, \beta}^J \in \operatorname{supp}(f)$:**
In $X$: all $q$ vertices of $M_0$ have degree $d$ and all $s_U$ vertices of $U_L$ have degree $d + 1$. Because $|M(X)| = q$ is already exhausted by $M_0$, we have **$M(X) = M_0$**, every vertex of $S_0$ has degree $\ge d + 1$ in $X$, $L(X) = U_L \sqcup (S_0 \cap L(X))$, $Z(X) \subseteq S_0$, and $X[S_0] = J$. Moreover, for **any** site $s \in S_0 \cap L(X)$ adjacent to at least one vertex of $U_L$: since $d_X(s) = d + 1$, $E(M_0, L(X)) = \varnothing$, and $s$ has at least one neighbor in $U_L$, we have $d_J(s) \le d$; since $d_J(s) \ne d$ by hypothesis, **$d_J(s) \le d - 1$**, forcing
$$
\big|N_X(s) \cap U_L\big| = (d + 1) - d_J(s) \ge 2! \tag{$\star$}
$$
Thus every site $s \in S_0 \cap L(X)$ touching $U_L$ is a **star center with $\ge 2$ leaves in $U_L$** inside the star forest $X[L(X)]$. Consequently, every vertex $w \in U_L$ has **at most one** neighbor in $S_0 \cap L(X)$ (two neighbors in $S_0 \cap L(X)$ would be two star centers joined to $w$, contradicting that $X[L(X)]$ is a star forest!), and hence has at least $(d + 1) - 1 = d \ge 2$ neighbors in $Z(X)$!

1. **Proof of $D_R \Phi_J = 0$ ($R \in \binom{S_0}{d - 1}$):**
   For any bidegree $(q - 1, s_U)$ monomial $a^{\alpha'} b^\beta$,
   $$
   [a^{\alpha'} b^\beta](D_R \Phi_J) = \frac{1}{\prod_A m_{\alpha'}(A)! \, \prod_B m_\beta(B)!} \sum_{s \in S_0 \setminus R} f\big(X_{\alpha' + \{R \cup \{s\}\},\; \beta}^J\big). \tag{1}
   $$
   If all summands vanish we are done. Otherwise, fix $s_0 \in S_0 \setminus R$ with $X_0 := X_{\alpha' + \{R \cup \{s_0\}\}, \beta}^J \in \operatorname{supp}(f)$, let $m_0 \in M_0$ have neighborhood $R \cup \{s_0\}$ in $X_0$, and form $R_{\text{card}} := X_0 - m_0 s_0$. Since $M(X_0) = M_0$ and $X_0$ has zero floor edges, $s_0 \in Z(X_0)$; by intrinsic separation on $X_0$, $d_{C(X_0)}(s_0) \ge d + 2$, so $d_{X_0}(s_0) \ge d + 3$ and $d_{R_{\text{card}}}(s_0) \ge d + 2$. Hence in $R_{\text{card}}$, $m_0$ is the unique vertex of degree $d - 1$ ($N_{R_{\text{card}}}(m_0) = R \subseteq S_0$), $M_0 \setminus \{m_0\}$ has degree $d$, $U_L$ and $S_0 \cap L(X_0)$ have degree $d + 1$, and every $z \in Z(X_0)$ has degree $\ge d + 2$.

   For any completion $X = R_{\text{card}} + e' \in \operatorname{supp}(f)$, we must have $e' = m_0 w$: cannot have $w \in M_0 \setminus \{m_0\}$ (floor edge $m_0 w$ in $X$); cannot have $w \in U_L$ (else $w$ rises to degree $d + 2$, giving $|Z(X)| = |Z| + 1 > |Z|$!). Therefore $w \in S_0 \setminus R$ (any $w \in S_0 \cap L(X_0)$ likewise gives $|Z(X)| = |Z| + 1$, so $f = 0$), and $R_{\text{card}} + m_0 w \cong X_{\alpha' + \{R \cup \{w\}\}, \beta}^J$. Thus the inner sum in (1) equals $\sum_{X \supset R_{\text{card}}} f(X) = 0$, so (1) vanishes, proving $D_R \Phi_J = 0$.

2. **Proof of $E \Phi_J = 0$:**
   By `BOX2A_OPERATOR_CLOSURE.md` Theorem 2 we have $s_U \ge |P| \ge 1$ (and if $s_U = 0$, $E \Phi_J = 0$ holds vacuously). Fix any bidegree $(q + 1, s_U - 1)$ monomial $a^{\alpha'} b^{\beta'}$. Exactly as in `BOX2A_OPERATOR_CLOSURE.md` Step 4.1 eq. (2),
   $$
   [a^{\alpha'} b^{\beta'}](E \Phi_J) = \frac{1}{\prod_A m_{\alpha'}(A)! \, \prod_B m_{\beta'}(B)!} \sum_{A \in \operatorname{supp}(\alpha')} m_{\alpha'}(A) \sum_{s' \in S_0 \setminus A} f\big(X_{\alpha' - \{A\},\; \beta' + \{A \cup \{s'\}\}}^J\big). \tag{2}
   $$
   If all summands vanish we are done. Otherwise, fix a term $(\alpha_0, \beta_0) = (\alpha' - \{A_0\}, \beta' + \{A_0 \cup \{s_0\}\})$ with $X_0 := X_{\alpha_0, \beta_0}^J \in \operatorname{supp}(f)$, let $x_0 \in U_L$ have neighborhood $A_0 \cup \{s_0\}$ in $X_0$ ($s_0 \in S_0$), and form $R := X_0 - x_0 s_0$. Put $M' := M_0 \cup \{x_0\}$ (size $q + 1$). We verify in all three cases of $s_0 \in S_0$ that every completion $X = R + e' \in \operatorname{supp}(f)$ has $e' = u s'$ with $u \in M'$ and $s' \in S_0 \setminus N_R(u)$ (for which $R + u s' \cong X_{\alpha' - \{N_R(u)\}, \beta' + \{N_R(u) \cup \{s'\}\}}^J$, matching (2) identically):

   - **Case 2a ($s_0 \in S_0 \cap L(X_0)$):**
     In $R$, the degree-$d$ set is $M' \cup \{s_0\}$ (size $q + 2$) and all other vertices retain degree $\ge d + 1$ ($Z(X_0)$ retains $\ge d + 2$). To restore $|M(X)| = q$, $e'$ must join two distinct vertices of $M' \cup \{s_0\}$, keeping $L(X) \supseteq U_L \setminus \{x_0\}$. By ($\star$), $|N_{X_0}(s_0) \cap U_L| \ge 2$, so $s_0$ retains at least one neighbor in $U_L \setminus \{x_0\} \subseteq L(X)$. By zero floor on $X$, $s_0 \notin M(X)$, forcing $e' = u s_0$ with $u \in M'$ (and $s_0 \in S_0 \setminus N_R(u)$).
   - **Case 2b ($s_0 \in Z(X_0)$ with $d_{X_0}(s_0) \ge d + 3$):**
     In $R$, every $z \in Z(X_0)$ (including $s_0$) retains degree $\ge d + 2$, $M'$ has degree $d$ (size $q + 1$), and $L(X_0) \setminus \{x_0\}$ has degree $d + 1$. For $X = R + e' \in \operatorname{supp}(f)$: $e'$ cannot be disjoint from $M'$ ($|M(X)| \ge q + 1$), cannot lie inside $M'$ ($|M(X)| = q - 1$), and cannot join $u \in M'$ to $w \in U_L \setminus \{x_0\}$ ($|Z(X)| = |Z| + 1 > |Z|$). Hence $e' = u s'$ with $u \in M'$ and $s' \in S_0 \setminus N_R(u)$.
   - **Case 2c ($s_0 \in Z(X_0)$ with $d_{X_0}(s_0) = d + 2$, an unloaded boundary site of $X_0$):**
     In $R$, $M'$ has degree $d$ (size $q + 1$), $s_0$ has degree $d + 1$, every $z \in Z(X_0) \setminus \{s_0\}$ has degree $\ge d + 2$, and $L(X_0) \setminus \{x_0\}$ has degree $d + 1$. As in Case 2b, $e'$ must join $u \in M'$ to some $w \in V \setminus (M' \cup N_R(u))$. Could $w \in U_L \setminus \{x_0\}$? Then $w$ rises to degree $d + 2$ (entering $Z(X)$), while every vertex of $Z(X_0) \setminus \{s_0\}$ already lies in $Z(X)$. By the consequence of ($\star$) proved above, $w \in U_L$ has at least $d \ge 2$ neighbors in $Z(X_0)$, hence at least $d - 1 \ge 1$ neighbor in $Z(X_0) \setminus \{s_0\} \subseteq Z(X)$, creating a safe edge in $Z(X)$, impossible! Therefore $w \in S_0 \setminus N_R(u)$.

   In all three cases, $\sum_{X \supset R} f(X) = 0$ equals the inner double sum of (2), proving $E \Phi_J = 0$.

3. **Proof of Parts 1–2 (Transfer of `(MU)`, `(H2)`, `(OFA)`, and immediate bounds):**
   Applying `BOX2A_OPERATOR_CLOSURE.md` Step 4.2 verbatim to $E \Phi_J = 0$ yields $\mathcal{D}_{A_1} \cdots \mathcal{D}_{A_{q+1}} \Phi_J = 0$. Computing $[D_R, E] = 2 \mathcal{H}_R$ yields $\mathcal{H}_R \Phi_J = 0$ for all $R \in \binom{S_0}{d - 1}$. Hence `OVERLAPPING_FACE_ANNIHILATION_ERC.md` Lemma 1 and Theorem 2 apply verbatim to $\Phi_J$ on site set $S_0$.

   For any $s \in S_0$ and any $X = X_{\alpha, \beta}^J \in \operatorname{supp}(f)$, because $V(C(X)) = U_L \sqcup S_0$ and $X[S_0] = J$, we have $d_J(s) + d_\beta(s) = d_{C(X)}(s) \ge d + 1$, so $d_\beta(s) \ge \max(0,\, d + 1 - d_J(s))$ across the entire support of $\Phi_J$.
   - If $J$ has an isolated vertex $s$ ($d_J(s) = 0$), we may take the support-wide floor $r_s = d + 1$; by `(MU)` and Lemma 1.2 of `OVERLAPPING_FACE_ANNIHILATION_ERC.md`, $q + 1 \le d + 1$ would force $\Phi_J = 0$, impossible, so $q \ge d + 1$.
   - If $J$ is edgeless ($d_J(s) = 0 \ne d$ for all $s \in S_0$), we may take $r_s = d + 1$ for **every** $s \in S_0$. If $q \le d + 1$, then for every $A \in \binom{S_0}{d}$ picking any $s \in A$ gives $1 > 0 \ge q - r_s$, so `(OFA)` gives $\mathcal{D}_A \Phi_J = 0$ for all $A$, and Lemma 1.2 forces $\Phi_J = 0$, contradiction; hence $q \ge d + 2$. Finally, for any Type I center $s \in S_0$ in $G$ (so $d_{\beta_G}(s) = d + 1$) and $s' \in S_0 \setminus \{s\}$, the case $c := c_{\mathcal{B}_U}(s, s') = 0$ is immediate from $q \ge d + 2 > d + 1$; when $c \ge 1$, deleting all $c$ rows $B_1, \dots, B_c \in \beta_G$ containing $\{s, s'\}$ leaves $s$ with $b$-degree $(d + 1) - c$, so in $[a^{\alpha_G} b^{\beta_{\text{res}}}](\mathcal{D}_{B_1 \setminus \{s\}} \cdots \mathcal{D}_{B_c \setminus \{s\}} \Phi_J)$ every nonzero completion must add $s$ to all $c$ faces uniquely (since every $X \in \operatorname{supp}(\Phi_J)$ has $d_\beta(s) \ge d + 1$), giving a positive multiple of $f(G) > 0$; thus $\mathcal{D}_{B_1 \setminus \{s\}} \cdots \mathcal{D}_{B_c \setminus \{s\}} \Phi_J \ne 0$, whence `(OFA)` at $s'$ ($r_{s'} = d + 1$) forces $q \ge (d + 1) + c$. $\square$
