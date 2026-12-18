# Partial-Pure Box 2A Closure ($r \ge d + 3$) and Direct Bidegreed Structural Bounds

Research note · 17 December 2026 · Two unrestricted general ERC extensions built on the independently refereed (`SOUND`) papers `STAR_FIBER_ERC.md`, `MINPATH_PARITY_ERC.md`, and `BOX2A_OPERATOR_CLOSURE.md`: (A) lifting the full $\mathfrak{sl}_2$ simultaneous $(q+1)$-unmasking and $(d-1)$-link unmasking engine from pure bipartite Box 2A to **arbitrary** zero-floor Box 2A graphs (allowing arbitrary nonpure low star forests and Type I/II centers) whenever $r = \min_{h \in Z} d_C(h) \ge d + 3$; and (B) the direct $\{d, d+1\}$-bidegreed packing, triangle-free $\rho = 3$ matching, and $\rho \ge 5$ order lower bound $(1 + d + d^2)(d + 1)$.

---

## 1. Main Theorems

Let $G$ be a finite simple isolate-free graph on $V := V(G)$ with $m = |E(G)| \ge 4$ edges, minimum degree $d = \delta(G) \ge 1$, $M = V_d(G)$, $L = V_{d+1}(G)$, $Z = \{v \in V : d_G(v) \ge d + 2\}$, $C = G - M$, $q = |M|$, and $P = \{x \in L : N_G(x) \subseteq Z\}$ (pure low vertices). Whenever $H \not\cong G$ is a hypothetical edge-deck rival with $\mathcal{ED}(H) = \mathcal{ED}(G)$, let $f(X) := \frac{\mathbf{1}_{\mathcal{L}(G)}(X)}{|\mathcal{L}(G)|} - \frac{\mathbf{1}_{\mathcal{L}(H)}(X)}{|\mathcal{L}(H)|}$ denote the signed rival measure on labeled simple graphs on $V$.

### Theorem A (Partial-Pure Box 2A Closure for $r \ge d + 3$ — All $d \ge 1$, Arbitrary Nonpure $G[L]$)
Let $G$ be a finite simple isolate-free graph with $m \ge 4$ (connected or disconnected) satisfying:
1. $M$ and $Z$ are independent (no $M$–$M$ edges and no safe edges);
2. there are **zero floor edges** ($E(M, L) = \varnothing$);
3. every high vertex $h \in Z$ has core degree **$d_C(h) \ge d + 3$**, so $r := \min_{h \in Z} d_C(h) \ge d + 3$.

Put $Z_{\min} := \{h \in Z : d_C(h) = r\}$ and $N_L := L \setminus P$ (nonpure low vertices; $N_L = \varnothing$ or $N_L \ne \varnothing$ are both allowed, with arbitrary star-forest structure in $G[L]$). Suppose $G$ admits a nonisomorphic edge-deck rival $H$ with $\mathcal{ED}(H) = \mathcal{ED}(G)$. Then:
1. **(All-$d$ purity at $Z_{\min}$)** For every $h \in Z_{\min}$, every core neighbor of $h$ is pure: $N_C(h) \subseteq P$ (hence $P \ne \varnothing$ and $|P| \ge r$).
2. **(Frozen-nonpure operator equations)** Fix a labeled copy of $G$ on $V$, put $M_0 := M$, $P_0 := P$, $N_0 := N_L$, $Z_0 := Z$, let $\alpha_G$ be the $M_0$-neighborhood multiset of $G$ on $Z_0$, and fix the labeled nonpure subgraph $G_{\text{np}} := G[N_0 \cup Z_0]$. For any multiset $\alpha$ of $q$ $d$-subsets of $Z_0$ and multiset $\beta$ of $|P|$ $(d+1)$-subsets of $Z_0$, let $X_{\alpha, \beta}^{\text{np}}$ denote a graph on $V$ extending $G_{\text{np}}$ with independent $M_0 \cup P_0$, no edges between $M_0 \cup P_0$ and $N_0$, $M_0$-neighborhood multiset $\alpha$, and $P_0$-neighborhood multiset $\beta$. Define the factorial-normalized polynomial
   $$
   \Phi_{\text{np}}(a, b) := \sum_{(\alpha, \beta)} \frac{f(X_{\alpha, \beta}^{\text{np}})}{\prod_A m_\alpha(A)! \, \prod_B m_\beta(B)!} \prod_{A \in \alpha} a_A \prod_{B \in \beta} b_B.
   $$
   Then **$E \Phi_{\text{np}} = 0$** (where $E = \sum_{|B| = d+1} (\sum_{h \in B} a_{B \setminus \{h\}}) \partial_{b_B}$) and **$D_R \Phi_{\text{np}} = 0$** for every $(d - 1)$-subset $R \subset Z_0$ (where $D_R = \sum_{z \in Z_0 \setminus R} \partial_{a_{R \cup \{z\}}}$). Consequently:
   - $\mathcal{D}_{A_1} \cdots \mathcal{D}_{A_{q+1}} \Phi_{\text{np}} = 0$ for all $d$-subsets $A_1, \dots, A_{q+1} \subseteq Z_0$, where $\mathcal{D}_A := \sum_{|B| = d+1,\, B \supset A} \partial_{b_B}$ (`(MU)` on pure rows);
   - $D_{\mathcal{B}_P, R} F_{\mathcal{B}_P} = 0$ for every $(d - 1)$-subset $R \subset Z_0$, where $F_{\mathcal{B}_P}(b) := (\prod_A m_{\alpha_G}(A)!) [a^{\alpha_G}] \Phi_{\text{np}}(a, b)$ and $D_{\mathcal{B}_P, R} := \sum_{\{u, v\} \subseteq Z_0 \setminus R,\; u \ne v} \partial_{b_{R \cup \{u, v\}}}$.
3. **(Immediate general closures)**
   - **Few-minimum-row closure:** Necessarily $q = |M| \ge r$ (so every $q < r$, in particular every $q \le d + 2$, is **unconditionally edge-reconstructible**).
   - **Pure disjointness & regular-$Z$ closure:** No pure low vertex $x \in P$ is adjacent to two distinct vertices of $Z_{\min}$. In particular, if every vertex of $Z$ has the same core degree $r \ge d + 3$ ($Z_{\min} = Z$), then $G$ is **unconditionally edge-reconstructible**.
   - **Pure-hypergraph `MINSTAR` & multiplicity shift:** Writing $\mathcal{B}_P$ for the $(d+1)$-uniform multihypergraph of pure low neighborhoods on $Z_0$, for every $h \in Z_{\min}$, every $B \in \mathcal{B}_P$ containing $h$ (with multiplicity $\mu = m_{\mathcal{B}_P}(B)$), and every $k \in B \setminus \{h\}$, there exists $w \in Z_0 \setminus B$ with **$d_C(w) = d_C(k) - 1$ AND $m_{\mathcal{B}_P}((B \setminus \{k\}) \cup \{w\}) = \mu - 1$**.

### Theorem B (Direct $\{d, d + 1\}$-Bidegreed Packing, Triangle-Free $\rho = 3$ Matching, and $\rho \ge 5$ Order Wall)
Let $G$ be a connected $\{d, d + 1\}$-bidegreed finite simple graph with minimum degree $d = \delta(G) \ge 2$ ($V(G) = M \sqcup L$, $M = V_d(G) \ne \varnothing$, $m \ge 4$) admitting a nonisomorphic edge-deck rival $H$ with $\mathcal{ED}(H) = \mathcal{ED}(G)$. Put $B := N_G(M)$, $B_u := N_G(u)$ for each $u \in M$, and $P := L \setminus B$. Then:
1. $M$ is independent, $|M| \ge d + 1$, $L \ne \varnothing$, $\rho(G) \in \{3, 5, 7, \dots\}$ is odd and fork-free, and every $b \in B$ has a unique neighbor in $M$ (so $B = \bigsqcup_{u \in M} B_u$ with $|B| = d|M|$).
2. If $\rho(G) = 3$: then $G[B]$ is a matching ($\Delta(G[B]) \le 1$), and **every edge $b_1 b_2 \in E(G[B])$ is triangle-free in $G$** ($N_G(b_1) \cap N_G(b_2) = \varnothing$).
3. If $\rho(G) \ge 5$: then $B$ is independent, every $p \in P$ has at most one neighbor in $B$, and therefore
   $$
   |V(G)| \ge (1 + d + d^2)|M| \ge (1 + d + d^2)(d + 1)
   $$
   (in particular, $|V(G)| \ge 21$ for $d = 2$, $|V(G)| \ge 52$ for $d = 3$, and $|V(G)| \ge 105$ for $d = 4$).

---

## 2. Proofs

### Proof of Theorem A

Assume $H \not\cong G$ with $\mathcal{ED}(H) = \mathcal{ED}(G)$. As in `BOX2A_OPERATOR_CLOSURE.md` §2, $H$ is isolate-free with the exact same $n, m$, degree histogram, edge-degree-pair multiset $\#(i, j)$ (so $M_H, Z_H$ are independent and $E(M_H, L_H) = \varnothing$), and common core $C_H \cong C_G =: C$. Because every $x \in L$ has $d_C(x) = d + 1$ (zero floor edges) while every $h \in Z$ has $d_C(h) \ge r \ge d + 3$, the sets $L = V_{d+1}(C)$, $Z = V_{\ge r}(C)$, $P = \{x \in V_{d+1}(C) : N_C(x) \subseteq V_{\ge r}(C)\}$, and $N_L = V_{d+1}(C) \setminus P$ are all **intrinsically determined by $C$**! Hence every $X \in \operatorname{supp}(f)$ has the same sizes $(q, |P|, |N_L|, |Z|)$, core $C(X) \cong C$, and pure-row multihypergraph $\mathcal{B}_P(X) \cong \mathcal{B}_P$.

1. **Proof of Part 1 (All-$d$ purity at $Z_{\min}$):**
   Fix $h \in Z_{\min}$ ($d_C(h) = r \ge d + 3$) and suppose for contradiction that some $x \in N_C(h) \setminus P$ is nonpure ($N_G(x) \cap L \ne \varnothing$). Form $R := G - xh$. Because $\sum_{X \supset R} f(X) = 0$ and $f(G) > 0$, there exists an opposite completion $G' = R + e' \in \operatorname{supp}(f)$ with $e' \ne xh$ ($G' \cong H$).
   In $R$: $d_R(x) = d$, $d_R(h) = d_G(h) - 1 \ge r - 1 \ge d + 2$, and all other vertices retain their $G$-degrees. To restore the parent degree histogram, $e'$ must join a vertex $u \in M \cup \{x\}$ (degree $d$) to a vertex $w$ of $R$-degree $d_G(h) - 1 \ge d + 2$ (so $w \in Z$).
   - Cannot have $u \in M$: otherwise $x$ remains at degree $d$ (entering $M(G')$), while $w \in Z$ does not lie in $L$, so EVERY vertex of $L \setminus \{x\}$ remains at degree $d + 1$ (in $L(G')$). Since $N_G(x) \cap L \ne \varnothing$, $x$ has a floor edge to $L \setminus \{x\} \subseteq L(G')$, contradicting $E(M(G'), L(G')) = \varnothing$!
   - Thus $u = x$, so $e' = xw$ ($w \in Z \setminus \{h\}$). Then $M(G') = M$ and $C' := C - xh + xw \cong C$. In $C'$, $h$ drops from core degree $r$ to $r - 1$ while $w$ rises from $d_C(w)$ to $d_C(w) + 1$, forcing $d_C(w) = r - 1$. Since $w \in Z$ has $d_C(w) \ge r$ by minimality of $r$, this is a contradiction!

   Hence $N_C(h) \subseteq P$ for every $h \in Z_{\min}$ (and since $r \ge d + 3$, $|P| \ge |N_C(h)| = r$).

2. **Proof of Part 2 (Frozen-nonpure operator equations):**
   Fix a labeled copy of $G$ on $V$, set $M_0 := M$, $P_0 := P$, $N_0 := N_L$, $Z_0 := Z$, and fix the labeled nonpure subgraph $G_{\text{np}} := G[N_0 \cup Z_0]$ (note that in $G$, every vertex of $N_0$ has degree $d + 1$ inside $G_{\text{np}}$ and at least one neighbor in $N_0$, and $Z_0$ is independent in $G_{\text{np}}$). Any two realizations of $X_{\alpha, \beta}^{\text{np}}$ differ by a permutation of $M_0$ and $P_0$ fixing $N_0 \cup Z_0$, so $f(X_{\alpha, \beta}^{\text{np}})$ is well-defined; whenever $X_{\alpha, \beta}^{\text{np}} \in \operatorname{supp}(f)$, all $q$ vertices of $M_0$ have degree $d$ and all $|P| + |N_L|$ vertices of $P_0 \cup N_0$ have degree $d + 1$, which by the common degree histogram forces every vertex of $Z_0$ to have degree $\ge d + 2$, hence $M(X) = M_0$, $L(X) = P_0 \cup N_0$, $Z(X) = Z_0$, $P(X) = P_0$, $N_L(X) = N_0$, $C(X) \cong C$, and $d_{C(X)}(z) \ge r \ge d + 3$ for all $z \in Z_0$.

   - **Verification of $E \Phi_{\text{np}} = 0$:** Fix any monomial $a^{\alpha'} b^{\beta'}$ of bidegree $(q + 1, |P| - 1)$. Exactly as in `BOX2A_OPERATOR_CLOSURE.md` Step 4.1 eq. (2),
     $$
     [a^{\alpha'} b^{\beta'}](E \Phi_{\text{np}}) = \frac{1}{\prod_A m_{\alpha'}(A)! \, \prod_B m_{\beta'}(B)!} \sum_{A \in \operatorname{supp}(\alpha')} m_{\alpha'}(A) \sum_{h' \in Z_0 \setminus A} f\big(X_{\alpha' - \{A\},\; \beta' + \{A \cup \{h'\}\}}^{\text{np}}\big). \tag{1}
     $$
     If every summand is zero we are done. Otherwise, fix a term $(\alpha_0, \beta_0) = (\alpha' - \{A_0\}, \beta' + \{A_0 \cup \{h_0\}\})$ with $X_0 := X_{\alpha_0, \beta_0}^{\text{np}} \in \operatorname{supp}(f)$, let $x_0 \in P_0$ have neighborhood $A_0 \cup \{h_0\}$, and form $R := X_0 - x_0 h_0$. In $R$:
     - $M' := M_0 \cup \{x_0\}$ (size $q + 1$) has every vertex at degree $d$ with $Z_0$-neighborhood multiset $\alpha'$;
     - $P' := P_0 \setminus \{x_0\}$ and $N_0$ have every vertex at degree $d + 1$;
     - **every** $z \in Z_0$ (including $h_0$, since $d_{X_0}(h_0) \ge d_{C(X_0)}(h_0) \ge d + 3$!) has degree **$d_R(z) \ge d + 2$**!

     Now let $X = R + e' \in \operatorname{supp}(f)$ be any completion:
     - $e'$ cannot be disjoint from $M'$ (else $|M(X)| \ge q + 1 > q$);
     - $e'$ cannot have both endpoints in $M'$ (else all remaining vertices of $M'$ give $|M(X)| = (q + 1) - 2 = q - 1 < q$);
     - $e'$ cannot join $u \in M'$ to $y \in P' \cup N_0$ (else $y$ rises to degree $d + 2$ while all $|Z|$ vertices of $Z_0$ already have degree $\ge d + 2$ in $R$, giving $|Z(X)| = |Z| + 1 > |Z|$!).
     Thus $e' = u h'$ with $u \in M'$ and $h' \in Z_0 \setminus N_R(u)$ (keeping $G_{\text{np}}$ completely untouched!), so $R + u h' \cong X_{\alpha' - \{N_R(u)\}, \beta' + \{N_R(u) \cup \{h'\}\}}^{\text{np}}$ and $\sum_{X \supset R} f(X) = 0$ gives precisely the inner sum of (1), proving $E \Phi_{\text{np}} = 0$.

   - **Verification of $D_R \Phi_{\text{np}} = 0$ ($|R| = d - 1$):** For any monomial $a^{\alpha'} b^\beta$ of bidegree $(q - 1, |P|)$,
     $$
     [a^{\alpha'} b^\beta](D_R \Phi_{\text{np}}) = \frac{1}{\prod_A m_{\alpha'}(A)! \, \prod_B m_\beta(B)!} \sum_{z \in Z_0 \setminus R} f\big(X_{\alpha' + \{R \cup \{z\}\},\; \beta}^{\text{np}}\big). \tag{2}
     $$
     If some term $X_0 := X_{\alpha' + \{R \cup \{z_0\}\}, \beta}^{\text{np}}$ lies in $\operatorname{supp}(f)$, let $m_0 \in M_0$ have neighborhood $R \cup \{z_0\}$ and form $R_{\text{card}} := X_0 - m_0 z_0$. In $R_{\text{card}}$: $m_0$ is the unique vertex of degree $d - 1$ ($N_{R_{\text{card}}}(m_0) = R$), $M_0 \setminus \{m_0\}$ has degree $d$, $P_0 \cup N_0$ has degree $d + 1$, and every $z \in Z_0$ has degree $\ge d + 3$ (since $d_{X_0}(z_0) \ge d + 3 + 1 = d + 4$). Any completion $X = R_{\text{card}} + e' \in \operatorname{supp}(f)$ must have $e' = m_0 w$: cannot have $w \in M_0 \setminus \{m_0\}$ (floor edge $m_0 w$ in $X$); cannot have $w \in P_0 \cup N_0$ (else $|Z(X)| = |Z| + 1 > |Z|$!). Hence $w \in Z_0 \setminus R$, proving $D_R \Phi_{\text{np}} = 0$.

   - Applying `BOX2A_OPERATOR_CLOSURE.md` Step 4.2 verbatim to $E \Phi_{\text{np}} = 0$ yields $\mathcal{D}_{A_1} \cdots \mathcal{D}_{A_{q+1}} \Phi_{\text{np}} = 0$. Computing $[D_R, E] = 2 D_{\mathcal{B}_P, R}$ and extracting $[a^{\alpha_G}]$ yields $D_{\mathcal{B}_P, R} F_{\mathcal{B}_P} = 0$.

3. **Proof of Part 3 (Immediate general closures):**
   Because every $h \in Z_{\min}$ satisfies $N_C(h) \subseteq P$ (Part 1), we have $d_{G_{\text{np}}}(h) = 0$ and hence $d_{C(X_{\alpha_G, \beta}^{\text{np}})}(h) = d_\beta(h)$ (while for every $z \in Z_0$, $d_{C(X_{\alpha_G, \beta}^{\text{np}})}(z) = d_{G_{\text{np}}}(z) + d_\beta(z) \ge r$ whenever $X_{\alpha_G, \beta}^{\text{np}} \in \operatorname{supp}(f)$).
   - **Few-minimum-row closure ($q < r$):** Pick $h \in Z_{\min}$ ($d_{\beta_G}(h) = r \ge q + 1$, so $|P| \ge r \ge q + 1$), pick $q + 1$ rows $B_1, \dots, B_{q+1}$ of $\beta_G$ containing $h$, set $A_i := B_i \setminus \{h\}$ and $\beta_{\text{res}} := \beta_G - \{\!\{B_1, \dots, B_{q+1}\}\!\}$. As in `BOX2A_OPERATOR_CLOSURE.md` Step 4.3, extracting $[a^{\alpha_G} b^{\beta_{\text{res}}}](\mathcal{D}_{A_1} \cdots \mathcal{D}_{A_{q+1}} \Phi_{\text{np}}) = 0$ forces all $q + 1$ added sites to equal $h$ (since $d_{G_{\text{np}}}(h) = 0$ and $h$ must rise from $r - (q + 1)$ to $\ge r$), yielding $f(G) = 0$, contradiction.
   - **Pure disjointness & regular-$Z$ closure:** If $B \in \beta_G$ contains two distinct $h, k \in Z_{\min}$, set $R := B \setminus \{h, k\}$ and $\beta' := \beta_G - \{B\}$ in $[b^{\beta'}](D_{\mathcal{B}_P, R} F_{\mathcal{B}_P}) = 0$: since $d_{G_{\text{np}}}(h) = d_{G_{\text{np}}}(k) = 0$, both $h$ and $k$ have partial core degree $d_{G_{\text{np}}}(\cdot) + d_{\beta'}(\cdot) = r - 1$ in $G_{\text{np}} \cup \beta'$ while all other vertices $z \in Z_0 \setminus R$ retain $d_{G_{\text{np}}}(z) + d_{\beta'}(z) = d_C(z) \ge r$, forcing $\{u, v\} = \{h, k\}$ uniquely and $f(G) = 0$, contradiction. If $Z_{\min} = Z$, then $N_C(Z) \subseteq P$ (so $P \ne \varnothing$ and every $B \in \beta_G$ has $|B| = d + 1 \ge 2$ vertices in $Z_{\min}$), immediate contradiction.
   - **Pure-hypergraph `MINSTAR` & multiplicity shift:** For $h \in Z_{\min}$, $B \in \beta_G$ containing $h$ (multiplicity $\mu$), and $k \in B \setminus \{h\}$ (so $k \notin Z_{\min}$, $d_C(k) \ge r + 1$), set $R := B \setminus \{h, k\}$ and $\beta' := \beta_G - \{B\}$ in $[b^{\beta'}](D_{\mathcal{B}_P, R} F_{\mathcal{B}_P}) = 0$. Because $d_{G_{\text{np}}}(k) + d_{\beta'}(k) = d_C(k) - 1 \ge r$ and every other $z \in Z_0 \setminus (R \cup \{h, k\})$ retains $d_{G_{\text{np}}}(z) + d_{\beta'}(z) = d_C(z) \ge r$, vertex $h$ is the unique vertex of $Z_0 \setminus R$ with partial core degree $d_{G_{\text{np}}}(h) + d_{\beta'}(h) = r - 1$ in $G_{\text{np}} \cup \beta'$; hence every nonzero term has the form $\{h, w\}$ ($w \in Z_0 \setminus (R \cup \{h\})$). Taking an opposite completion $w \ne k$ gives $B' = (B \setminus \{k\}) \cup \{w\} \ne B$ with $C' \cong C$ and $\mathcal{B}_P' \cong \mathcal{B}_P$; preserving the core degree multiset of $C$ forces $d_C(w) = d_C(k) - 1$, and preserving the hyperedge-multiplicity multiset of $\mathcal{B}_P$ forces $m_{\mathcal{B}_P}(B') = \mu - 1$. $\square$

---

### Proof of Theorem B

Assume $G$ is connected, $\{d, d+1\}$-bidegreed ($d \ge 2$, $m \ge 4$), and admits a rival $H \not\cong G$.

1. By `STAR_FIBER_ERC.md` Theorem 2 at $t = 0$, $M$ is independent (hence $L \ne \varnothing$, since $d \ge 2$), and for any $u \in M$, all $d$ neighbors of $u$ lie in $L = V_{d+1}(G)$, so `(VP)` at $i = d$ gives $d = |N_G(u) \cap L| \le |M| - 1$, i.e. $|M| \ge d + 1 \ge 3$. Since $G$ is connected with $V(G) = M \sqcup L$ and $|M| \ge 3$, $\rho(G) < \infty$, so `MINPATH_PARITY_ERC.md` forces $\rho(G) \in \{3, 5, 7, \dots\}$ odd and fork-free. Because $\rho(G) \ge 3$, no vertex $b \in B = N_G(M)$ can have two distinct neighbors in $M$ (which would form a length-$2$ bridge path), so $B = \bigsqcup_{u \in M} B_u$ with $|B_u| = d$ and $|B| = d|M|$.

2. **Case $\rho(G) = 3$:** Exactly as in `STAR_FIBER_ERC.md` Corollary 4.2 (applied directly to $G$ via Theorem 3 of `STAR_FIBER_ERC.md` instead of $F_C$), $G[B]$ is a matching ($\Delta(G[B]) \le 1$) and each block $B_u$ is independent (an edge inside $B_u$ gives an edge inside $B_u$ in $J_u$, violating `STAR_FIBER_ERC.md` Theorem 3). Now let $b_1 b_2 \in E(G[B])$ be any matching edge, with $b_1 \in B_{u_0}$ and $b_2 \in B_{u_3}$ ($u_0 \ne u_3 \in M$), so $\gamma = (u_0, b_1, b_2, u_3)$ is a shortest $(d, d+1)$-bridge path of length $3$. Suppose for contradiction that $b_1$ and $b_2$ share a common neighbor $p \in V(G)$ (necessarily $p \in P = L \setminus B$, since $u_0 \ne u_3$ and $G[B]$ is a matching). By `MINPATH_PARITY_ERC.md` Theorem Part 3 (and Corollary 2), the 2-step rotation
   $$
   G_2 := (G - u_0 b_1 + u_0 u_3) - b_1 b_2 + b_1 u_0 = G - b_1 b_2 + u_0 u_3
   $$
   satisfies $G_2 \cong G$ (in particular $\rho(G_2) = \rho(G) = 3$). In $G_2$, $b_1$ and $b_2$ drop from degree $d + 1$ to $d$ (so $b_1, b_2 \in M(G_2)$), while $p$ retains degree $d + 1$ ($p \in L(G_2)$) and retains both edges $p b_1$ and $p b_2$! Thus $b_1 - p - b_2$ is a length-$2$ $(d, d + 1)$-bridge path in $G_2$, contradicting $\rho(G_2) = 3$! Hence $N_G(b_1) \cap N_G(b_2) = \varnothing$.

3. **Case $\rho(G) \ge 5$:** Applying `STAR_FIBER_ERC.md` Theorem 3 directly to $G$ (verbatim as in `STAR_FIBER_ERC.md` Corollary 4.2, with $d$ in place of $r$), $B$ is independent and every $p \in P$ has at most one neighbor in $B$; since each $b \in B$ sends $d$ edges to $P$, double-counting gives $|P| \ge d|B| = d^2 |M|$, and therefore $|V(G)| = |M| + |B| + |P| \ge (1 + d + d^2)|M| \ge (1 + d + d^2)(d + 1)$. $\square$
