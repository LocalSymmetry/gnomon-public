# Zero-Floor Star-Forest Rigidity, No-Pure Box 2A Closure, and Simultaneous $(|M|+1)$-Mixed-Cut Unmasking

Research note · 17 December 2026 · Unrestricted general ERC closures for zero-floor and no-safe-edge (Box 2A) graphs across all $d \ge 1$, developed from earlier (`xhigh`) Round 2 guidance and expanded with an exact factorial-normalized polynomial derivation of $E\Phi = 0$ and complete completion-recognition proofs (citing only Step 1 of `MINPATH_PARITY_ERC.md` for common degree histograms and Theorem 1 (L2) of `STAR_FIBER_ERC.md`).

---

## 1. Setup and Main Theorems

Let $G$ be a finite simple isolate-free graph with $m = |E(G)| \ge 4$ edges and minimum degree $d = \delta(G) \ge 1$. Partition $V(G)$ into
$$
M = \{v : d_G(v) = d\}, \qquad L = \{v : d_G(v) = d + 1\}, \qquad Z = \{v : d_G(v) \ge d + 2\},
$$
and put $C := G - M$, $q := |M|$, $s := |L|$. Call an edge **floor** if it joins $M$ to $L$, **double** if it joins $L$ to $L$, **mixed** if it joins $L$ to $Z$, **selected** if it joins $M$ to $Z$, and **safe** if it joins $Z$ to $Z$. Call a vertex $x \in L$ **pure** if $N_G(x) \subseteq Z$ (no neighbor in $M \cup L$), and let $P \subseteq L$ be the set of pure low vertices.

### Theorem 1 (Universal Zero-Floor Star-Forest Theorem — Box 2A and Box 2B)
Let $G$ be any finite simple isolate-free graph with $m \ge 4$ and **zero floor edges** ($E(M, L) = \varnothing$; safe edges are permitted). If $G$ admits a nonisomorphic edge-deck rival $H$, then $G[L]$ is a **star forest** (a disjoint union of stars $K_{1, a}$ and isolated vertices; equivalently, no edge of $G[L]$ joins two vertices of $G[L]$-degree at least $2$).

### Theorem 2 (No-Pure Box 2A Closure — All $d \ge 1$)
Let $G$ be a finite simple isolate-free graph with $m \ge 4$ satisfying:
1. $M$ and $Z$ are independent (no $M$–$M$ edges and **no safe edges**);
2. there are **zero floor edges** ($E(M, L) = \varnothing$);
3. every high vertex $h \in Z$ has core degree $d_C(h) \ge d + 2$ (intrinsic high/low separation in $C = G - M$);
4. $P = \varnothing$ (every low vertex $x \in L$ has at least one neighbor in $L$).

Then $G$ is **unconditionally edge-reconstructible** (for every $d \ge 1$, including $d = 1$).

### Theorem 3 (Pure-Neighbor Bounds for Low-Degree $G[L]$ — $d \ge 2$)
Under hypotheses (1)–(3) of Theorem 2 (allowing $P \ne \varnothing$), assume $d \ge 2$ and let $r := \min_{h \in Z} d_C(h) \ge d + 2$ and $Z_{\min} := \{h \in Z : d_C(h) = r\}$. If $G$ admits a nonisomorphic edge-deck rival $H$, then:
1. For every $h \in Z_{\min}$: if $r > d + 2$ or $|N_G(h) \cap M| > 0$, then **every core neighbor of $h$ is pure** ($N_C(h) \subseteq P$); otherwise ($r = d + 2$ and $N_G(h) \cap M = \varnothing$), any nonpure neighbor $x \in N_C(h) \setminus P$ requires the existence of a vertex $w \in L$ with $d_{G[L]}(w) \ge d$.
2. In particular, if $\Delta(G[L]) \le d - 1$, then every core neighbor of every $h \in Z_{\min}$ is pure, the neighborhoods $\{N_C(h) : h \in Z_{\min}\}$ are **pairwise disjoint** subsets of $P$, and hence $|P| \ge r |Z_{\min}|$.

### Theorem 4 (Simultaneous $(|M| + 1)$-Mixed-Cut Unmasking & Few-Minimum-Row Closure — All $d \ge 1$)
Let $G$ be a finite simple isolate-free graph with $m \ge 4$ in the **pure bipartite Box 2A regime**:
1. $M$, $L$, and $Z$ are all independent, and $E(M, L) = \varnothing$ (so $G$ is bipartite between $M \cup L$ and $Z$, with $P = L$);
2. every high vertex $h \in Z$ has core degree $d_C(h) = |N_G(h) \cap L| \ge d + 2$.

Set $q := |M|$ and $r := \min_{h \in Z} d_C(h) \ge d + 2$.
1. **(Unmasked $(q + 1)$-row operator equation)** Suppose $G$ admits a nonisomorphic edge-deck rival $H$ with $\mathcal{ED}(H) = \mathcal{ED}(G)$, and let $f(X) := \frac{\mathbf{1}_{\mathcal{L}(G)}(X)}{|\mathcal{L}(G)|} - \frac{\mathbf{1}_{\mathcal{L}(H)}(X)}{|\mathcal{L}(H)|}$ on $V := V(G)$. Fix a partition $V = M_0 \sqcup L_0 \sqcup Z_0$ with $|M_0| = q$, $|L_0| = s$, $|Z_0| = |Z|$; for each multiset $\alpha$ of $q$ $d$-subsets of $Z_0$ and multiset $\beta$ of $s$ $(d+1)$-subsets of $Z_0$, let $X_{\alpha, \beta}$ denote a bipartite graph on $(M_0 \sqcup L_0, Z_0)$ realizing $M_0$-neighborhood multiset $\alpha$ and $L_0$-neighborhood multiset $\beta$, and form the factorial-normalized rival polynomial
   $$
   \Phi(a, b) := \sum_{(\alpha, \beta)} \frac{f(X_{\alpha, \beta})}{\prod_A m_\alpha(A)! \, \prod_B m_\beta(B)!} \prod_{A \in \alpha} a_A \prod_{B \in \beta} b_B.
   $$
   Then $E \Phi = 0$, where $E := \sum_{|B| = d + 1} \big(\sum_{h \in B} a_{B \setminus \{h\}}\big) \partial_{b_B}$, and consequently for **every** choice of $q + 1$ $d$-subsets $A_1, \dots, A_{q+1} \subseteq Z_0$,
   $$
   \mathcal{D}_{A_1} \cdots \mathcal{D}_{A_{q+1}} \Phi = 0, \qquad \mathcal{D}_A := \sum_{\substack{|B| = d + 1 \\ B \supset A}} \partial_{b_B}. \tag{MU}
   $$
2. **(Few-minimum-row closure)** If **$q = |M| < r = \min_{h \in Z} d_C(h)$** (in particular, for every $q \le d + 1$, including every single-minimum graph $q = 1$), then **$G$ is unconditionally edge-reconstructible** (for all $d \ge 1$).
3. **(Multi-pivot unique-shadow closure)** More generally, suppose there exist nonnegative integers $(t_h)_{h \in Z_{\min}}$ with $t_h \le r$ and $\sum_{h \in Z_{\min}} t_h = q + 1$, together with $q + 1$ **pairwise distinct** low vertices partitioned into subsets $(S_h)_{h \in Z_{\min}}$ with $|S_h| = t_h$ and $S_h \subseteq N_G(h) \cap L$, indexed as $x_1, \dots, x_{q+1}$ with residual $d$-sets $A_i := N_G(x_i) \setminus \{h^{(i)}\}$ (where $x_i \in S_{h^{(i)}}$), such that **every** balanced reassignment $(h_1, \dots, h_{q+1}) \in \prod_{i=1}^{q+1} (Z_{\min} \setminus A_i)$ having $|\{i : h_i = h\}| = t_h$ for all $h \in Z_{\min}$ that restores the core isomorphism class $C$ (replacing the $q + 1$ low rows $N_G(x_i)$ with $A_i \cup \{h_i\}$ while keeping the $M$-multiset and remaining $L$-rows fixed) produces a graph isomorphic to $G$. Then **$G$ is edge-reconstructible**. *(Notice that under the assumption of a rival $H$, Corollary 5 below implies that the neighborhoods $\{N_G(h) \cap L : h \in Z_{\min}\}$ are pairwise disjoint, so any choice of $t_h$ neighbors per pivot $h \in Z_{\min}$ automatically yields $q + 1$ pairwise distinct low vertices.)*

### Corollary 5 (No Pair of Minimum-Core-Degree High Vertices Shares a Pure Low Neighbor)
Under the hypotheses of Theorem 4 (for **all** $d \ge 1$, connected or disconnected): if $G$ admits a nonisomorphic edge-deck rival $H$, then no vertex $x \in L$ is adjacent to two distinct vertices $h, k \in Z_{\min}$.

*(Remark on sharpness of (MU): one cannot replace $q + 1$ in (MU) by $1$. With a distinguished site $o$ and disjoint pairs $\{u_i^0, u_i^1\}_{i=1}^d$, $\{v_i^0, v_i^1\}_{i=1}^d$, the polynomial $\Phi = B_U A_V - B_V A_U$ of $a$-degree $q = 1$ (where $A_U = \sum_\epsilon (-1)^{|\epsilon|} a_{U_\epsilon}$ and $B_U = \sum_\epsilon (-1)^{|\epsilon|} b_{\{o\} \cup U_\epsilon}$, and similarly $A_V, B_V$) is annihilated by both $E$ and all selected-edge operators $D_R := \sum_{z \notin R} \partial_{a_{R \cup \{z\}}}$ ($|R| = d - 1$), yet $\mathcal{D}_{U_\epsilon} \Phi = (-1)^{|\epsilon|} A_V \ne 0$.)*

---

## 2. Proofs

Assume throughout that $H \not\cong G$ is a finite simple graph with $\mathcal{ED}(H) = \mathcal{ED}(G)$ ($m \ge 4$, $G$ isolate-free). As in `MINPATH_PARITY_ERC.md` Step 1, $H$ is also isolate-free with identical vertex count $n$, edge count $m$, and degree histogram (hence $\delta(H) = d$, $|M_H| = |M|$, $|L_H| = |L|$, $|Z_H| = |Z|$). Furthermore, subtracting each card's degree histogram from the parent degree histogram determines the unordered endpoint-degree pair of every deleted edge, so the **edge-degree-pair multiset** $\#(i, j)$ ($i \le j$) is an exact deck invariant! In particular, the absence of $M$–$M$ edges ($\#(d, d) = 0$), floor edges ($\#(d, d+1) = 0$), double edges ($\#(d+1, d+1) = 0$), or safe edges ($\#(i, j) = 0$ for all $i, j \ge d + 2$) holds in $H$ whenever it holds in $G$.

Whenever $M$ is independent and $E(M, L) = \varnothing$, since $d \ge 1$ and $M \ne \varnothing$, there are $t = d|M| \ge 1$ selected edges ($M$–$Z$). Any edge-deleted card with $n_{d - 1} = 1$ must arise by deleting an edge incident to $M$ (i.e. a selected edge, since $\#(d, d) = \#(d, d+1) = 0$), which leaves exact degree-$\le d$ vertex set $M$ (one vertex at $d - 1$ and $|M| - 1$ at $d$, while every vertex of $C$ keeps degree $\ge d + 1$). Removing all vertices of degree $\le d$ from any such card recovers the induced core canonically, so **$C_H \cong C_G =: C$** automatically.

Let $f(X) = \frac{\mathbf{1}_{\mathcal{L}(G)}(X)}{|\mathcal{L}(G)|} - \frac{\mathbf{1}_{\mathcal{L}(H)}(X)}{|\mathcal{L}(H)|}$ on $V := V(G)$, satisfying $\sum_{X \supset R,\; |E(X)| = m} f(X) = 0$ for every $(m - 1)$-edge graph $R$ on $V$.

---

### Step 1. Proof of Theorem 1 (Universal Zero-Floor Star-Forest Theorem)

Suppose $E(M, L) = \varnothing$ (so $\#(d, d+1) = 0$ in both $G$ and $H$) and $xy \in E(G[L])$ is a double edge. Delete $xy$ from $G$. In $R := G - xy$, $x$ and $y$ drop from degree $d + 1$ to degree $d$, while every other vertex retains its $G$-degree; hence the degree-$d$ set of $R$ is $M \cup \{x, y\}$, and the degree-$(d + 1)$ set of $R$ is $L \setminus \{x, y\}$.

Because $\sum_{X \supset R} f(X) = 0$ and $G \supset R$ has $f(G) > 0$, there exists an opposite repair $G' = R + e' \in \operatorname{supp}(f)$ with $f(G') < 0$ (hence $G' \cong H$ and $e' \ne xy$). To restore the parent degree histogram (which has $|M|$ vertices of degree $d$ and $|L|$ vertices of degree $d + 1$), $e'$ must join two distinct vertices of $M \cup \{x, y\}$ (raising both from $d$ to $d + 1$, leaving the remaining $|M|$ vertices of $M \cup \{x, y\}$ as $M(G')$, and leaving all of $L \setminus \{x, y\}$ in $L(G')$). Because $e' \ne xy$, at least one of $x, y$ — say $x$ — is not an endpoint of $e'$, so $x \in M(G')$. Because $G' \cong H$ has zero floor edges, $x$ cannot have any neighbor in $L \setminus \{x, y\} \subseteq L(G')$. Hence $N_G(x) \cap L = \{y\}$, i.e. $d_{G[L]}(x) = 1$.

Thus every edge of $G[L]$ has an endpoint of degree $1$ in $G[L]$: no component of $G[L]$ can contain a path of length $3$ (whose middle edge joins two vertices of degree $\ge 2$) or a cycle, so every component of $G[L]$ is a star $K_{1, a}$ ($a \ge 0$). $\square$

---

### Step 2. Proof of Theorem 2 (No-Pure Box 2A Closure)

Assume hypotheses (1)–(4) of Theorem 2. By the preliminaries, $M_H, Z_H$ are independent, $H$ has zero floor edges, and $C_H \cong C_G =: C$. By hypothesis (3), every vertex of $Z$ has $d_C(h) \ge d + 2$, whereas every vertex of $L$ has $d_C(x) = d_G(x) = d + 1$ (since $E(M, L) = \varnothing$). Hence $L = V_{d+1}(C)$ and $Z = V_{\ge d+2}(C)$ are intrinsically determined by $C$, so the no-pure property ($P = \varnothing$, i.e. every vertex of $V_{d+1}(C)$ has a neighbor in $V_{d+1}(C)$) holds in **$H$ as well as $G$**! By Theorem 1, both $G[L]$ and $H[L_H]$ are star forests with no isolated vertices.

Choose $h \in Z$ minimizing $r := d_C(h) \ge d + 2$, and pick any neighbor $x \in N_C(h)$ (necessarily $x \in L$, since $Z$ is independent). Consider any completion $G' = (G - xh) + e'$ ($e' \ne xh$) in $\operatorname{supp}(f)$, where $G' \cong G$ or $G' \cong H$. We show that **every** such completion satisfies $G' \cong G$ (for an appropriately chosen $x \in N_C(h)$ when $d = 1$), contradicting $\sum_{X \supset G - xh} f(X) = 0$.

1. **Every completion $G' = (G - xh) + e' \in \operatorname{supp}(f)$ is unmasked (restores $x$ to degree $d + 1$):**
   In $R := G - xh$, $d_R(x) = d$, $d_R(h) = d_G(h) - 1$, and all other vertices retain their $G$-degrees. To restore the parent degree histogram, $e'$ must join a vertex $u$ of $R$-degree $d$ (i.e. $u \in M \cup \{x\}$) to a vertex $w$ of $R$-degree $d_G(h) - 1$.

   Suppose for contradiction that $u \ne x$ (so $u = m_0 \in M$ and $x$ stays at degree $d$, entering $M(G')$; note $d_G(h) - 1 \ge d + 1 > d$, so the two endpoint degrees are distinct). Because $G'$ has zero floor edges, every vertex of $N_G(x) \cap L$ (nonempty by $P = \varnothing$) must rise out of degree $d + 1$ in $G'$. Only the single endpoint $w$ of $e' = m_0 w$ can rise from $d + 1$ to $d + 2$, forcing $N_G(x) \cap L = \{w\}$ (so $w \in L \setminus \{x\}$ and $w \ne h$) and $d_R(w) = d + 1 = d_G(h) - 1$, hence $d_G(h) = d + 2$. Because $d_G(h) = d_C(h) + |N_G(h) \cap M|$ and $d_C(h) \ge d + 2$, this forces **$d_C(h) = d + 2$ and $N_G(h) \cap M = \varnothing$**.

   Now examine $m_0$ in $G' = G - xh + m_0 w$: $m_0$ rises to degree $d + 1$ ($m_0 \in L(G')$). All $d$ of $m_0$'s old neighbors in $G$ lay in $Z \setminus \{h\}$ (since $M$ is independent, $E(M, L) = \varnothing$, and $m_0 h \notin E(G)$), so all $d$ remain in $Z(G')$; and $m_0$'s new neighbor $w$ rose to degree $d + 2$ ($w \in Z(G')$). Thus all $d + 1$ neighbors of $m_0$ in $G'$ lie in $Z(G')$, making $m_0$ a **pure low vertex** in $G'$, contradicting $P(G') = \varnothing$!

   Therefore $u = x$, so $e' = xw$ ($w \ne h$, $xw \notin E(G)$) with $d_R(w) = d_G(h) - 1$.

2. **Forcing $w \in L$, $r = d + 2$, and $N_G(h) \cap M = \varnothing$:**
   Since $e' = xw$ does not touch $M$ and restores $x$ to degree $d + 1$, we have $M(G') = M$ and $C' := C - xh + xw \cong C$. In $C'$, $h$ dropped from core degree $r$ to $r - 1$, while $w$ rose from $d_C(w)$ to $d_C(w) + 1$; preservation of the core degree histogram forces $d_C(w) = r - 1$. By minimality of $r = \min_{z \in Z} d_C(z)$, no vertex of $Z$ has core degree $r - 1$, so **$w \in L$**. Hence $d_C(w) = d + 1 = r - 1 \implies r = d + 2$, and $d_G(h) - 1 = d_R(w) = d + 1 \implies d_G(h) = d + 2 \implies N_G(h) \cap M = \varnothing$. In $G'$, $w$ enters $Z(G')$ and $h$ enters $L(G')$, with $Z(G') = (Z \setminus \{h\}) \cup \{w\}$ and $L(G') = (L \setminus \{w\}) \cup \{h\}$.

   Because $Z(G')$ is independent, $w$ has no neighbor in $Z \setminus \{h\}$. Put $\epsilon := \mathbf{1}_{hw \in E(G)}$. Since $w \in L$ has $N_G(w) \cap M = \varnothing$ and $N_G(w) \cap Z \subseteq \{h\}$, we have $|N_G(w) \cap L| = d + 1 - \epsilon$ (and $x \notin N_G(w) \cap L$ as $xw \notin E(G)$). Likewise $N_G(h) \subseteq L$ (as $N_G(h) \cap M = \varnothing$ and $Z$ is independent), so $h$ has exactly $|N_G(h) \setminus \{x, w\}| = (d + 2) - 1 - \epsilon = d + 1 - \epsilon$ neighbors in $L(G')$!

3. **Case $d \ge 2$:**
   Here $d + 1 - \epsilon \ge d \ge 2$, so in the star forest $G'[L(G')]$ (Theorem 1), $h$ has degree $d + 1 - \epsilon \ge 2$ and is therefore a star center; consequently every $y \in N_G(h) \setminus \{x, w\}$ has degree $1$ in $G'[L(G')]$, meaning $h$ is $y$'s **unique** neighbor in $L(G') = (L \setminus \{w\}) \cup \{h\}$. Because $y \in L$ was nonpure in $G$, $y$ had at least one neighbor in $L$ in $G$; that neighbor cannot lie in $L \setminus \{w\}$, so $yw \in E(G)$. Thus $N_G(h) \setminus \{x, w\} \subseteq N_G(w) \cap L$. Since both sets have exact size $d + 1 - \epsilon$, equality holds:
   $$
   N_G(h) \setminus \{x, w\} = N_G(w) \cap L.
   $$
   Because $N_G(h) \setminus \{w\} = \{x\} \cup (N_G(h) \setminus \{x, w\})$ and $N_G(w) \setminus \{h\} = N_G(w) \cap L$, the transposition swapping $h \leftrightarrow w$ (fixing all other vertices of $V$) maps $G$ isomorphically onto $G' = G - xh + xw$. Hence **every** completion of $G - xh$ in $\operatorname{supp}(f)$ is isomorphic to $G$ (having the same sign $f(G) > 0$), contradicting $\sum_{X \supset G - xh} f(X) = 0$.

4. **Case $d = 1$:**
   We may assume $r = 3$ and $N_G(h) \cap M = \varnothing$ (otherwise Step 2.2 already rules out every completion $e' \ne xh$ for arbitrary $x \in N_C(h)$). Here every $u \in L$ has degree $2$ in $G$, so every component of the isolate-free star forest $G[L]$ (Theorem 1) has max degree $\le 2$ and no cycles, hence is either $P_2$ or $P_3$; since $E(M, L) = \varnothing$, the two degree-$1$ endpoints of each component each send their remaining edge to $Z$. Thus suppressing $L$ turns $C$ into a multigraph (allowing loops and parallel edges) on $Z$ in which every edge is subdivided into a thread of length $3$ (from $P_2$) or $4$ (from $P_3$); the same holds for every $G' \in \operatorname{supp}(f)$. Our vertex $h \in Z$ has $d_C(h) = 3$, $N_G(h) \cap M = \varnothing$, and three incident thread-ends in $L$ (hence at most one incident loop thread).
   - **Choice of $x \in N_C(h)$:** If $h$ is incident to a loop thread in $C$, let $x \in N_C(h)$ be the unique non-loop incidence of $h$. Otherwise, the three distinct threads incident to $h$ join $h$ to vertices of $Z \setminus \{h\}$ and have lengths $(\ell_1, \ell_2, \ell_3) \in \{3, 4\}^3$; by the pigeonhole principle two are equal (say $\ell_2 = \ell_3$), and we choose $x \in N_C(h)$ on the remaining thread (of length $\ell_1$).
   - Now let $G' = G - xh + xw \in \operatorname{supp}(f)$ ($w \in L$).
     - *Subcase $\epsilon = 0$ ($hw \notin E(G)$):* Then $d_{G[L]}(w) = 2$ (center of a $P_3$ component $u_1 - w - u_2$ of $G[L]$), while $h$ has degree $2$ in $G'[L(G')]$ with neighbors $\{y_1, y_2\} = N_G(h) \setminus \{x\}$. Since every component of $G'[L(G')]$ is $P_2$ or $P_3$, both $y_1, y_2$ have degree $1$ in $G'[L(G')]$, forcing $y_1, y_2 \in N_G(w) \cap L = \{u_1, u_2\}$ as in Case $d \ge 2$; thus the transposition $(h\; w)$ gives $G' \cong G$.
     - *Subcase $\epsilon = 1$ ($hw \in E(G)$):* Write $N_G(h) = \{x, w, y\}$. If $h$ lies on a loop thread (whose cycle is $h - w - y - h$ or $h - w - u - y - h$, disjoint from $x$), deleting $xh$ and adding $xw$ merely shifts the attachment point of $x$ one step around the loop (from $h$ to $w$), so rotating that cycle by one step ($h \mapsto w \mapsto y \mapsto h$ or $h \mapsto w \mapsto u \mapsto y \mapsto h$) and fixing all vertices outside the cycle gives an isomorphism $G' \cong G$. If $h$ does not lie on a loop, then $w$ and $y$ lie on the two distinct threads $T_w, T_y$ joining $h$ to vertices $z_w, z_y \in Z \setminus \{h\} \subseteq Z(G')$ of equal length $\ell_2 = \ell_3 =: \ell \in \{3, 4\}$; in $G' = G - xh + xw$, $w \in Z(G')$ and $h \in L(G')$, turning $T_w$ into a thread from $w$ to $z_w$ of length $\ell - 1$ and $T_y$ into a thread from $w$ (via $h$) to $z_y$ of length $\ell + 1$. Since every thread of $G'$ must have length in $\{3, 4\}$, we need $\ell - 1 \ge 3$ and $\ell + 1 \le 4$, impossible!

   Thus in every case, every completion of $G - xh$ in $\operatorname{supp}(f)$ is isomorphic to $G$, contradicting $\sum_{X \supset G - xh} f(X) = 0$. This proves Theorem 2. $\square$

---

### Step 3. Proof of Theorem 3 (Pure-Neighbor Bounds for Low-Degree $G[L]$)

Assume hypotheses (1)–(3) of Theorem 2, $d \ge 2$, and let $h \in Z_{\min}$ ($d_C(h) = r \ge d + 2$). Suppose $x \in N_C(h) \setminus P$ is a **nonpure** neighbor of $h$ (so $N_G(x) \cap L \ne \varnothing$). Because $\sum_{X \supset G - xh} f(X) = 0$ and $f(G) > 0$, there exists an opposite repair $G' = (G - xh) + e' \in \operatorname{supp}(f)$ ($G' \cong H$, $e' \ne xh$):
- **If $G'$ is masked ($e' = m_0 w$ with $m_0 \in M$, leaving $x \in M(G')$):** Exactly as in Step 2.1, since $G'$ has zero floor edges, $N_G(x) \cap L = \{w\}$ must be promoted to degree $d + 2$, forcing $d_G(h) = d + 2$, hence $r = d_C(h) = d + 2$ and $N_G(h) \cap M = \varnothing$. Furthermore, since $w$ enters $Z(G')$ and $Z(G') = (Z \setminus \{h\}) \cup \{w\}$ is independent, $w$ has no neighbor in $Z \setminus \{h\}$; since $E(M, L) = \varnothing$, $N_G(w) \subseteq L \cup \{h\}$, giving $d_{G[L]}(w) \ge (d + 1) - 1 = d$!
- **If $G'$ is unmasked ($e' = xw$):** Exactly as in Step 2.2, $C' = C - xh + xw \cong C$ forces $w \in L$, $r = d + 2$, $N_G(h) \cap M = \varnothing$, and $N_G(w) \subseteq L \cup \{h\}$, again giving $d_{G[L]}(w) \ge d$!

This proves Part 1 of Theorem 3.

For Part 2, assume $\Delta(G[L]) \le d - 1$. Then no vertex $w \in L$ satisfies $d_{G[L]}(w) \ge d$, so Part 1 forces $N_C(h) \subseteq P$ for every $h \in Z_{\min}$. Now suppose for contradiction that some pure low vertex $x \in P$ is adjacent to two distinct vertices $h, k \in Z_{\min}$. Apply the unmasked two-cut star-fiber identity **(L2)** of `STAR_FIBER_ERC.md` Theorem 1 to $x \in L$, $K := G - x$, and $T := N_G(x) \setminus \{h, k\}$:
$$
\sum_{\substack{\{a, b\} \subseteq V(K) \setminus T \\ a \ne b}} f\big(K + x(T \cup \{a, b\})\big) = 0. \tag{1}
$$
Consider any completion $X := K + x(T \cup \{a, b\}) \in \operatorname{supp}(f)$, and put $C_T := (C - x) + xT$:
- In $K + xT$, every $m \in M$ has degree $d$ (since $E(M, L) = \varnothing$), every $y \in L \setminus \{x\}$ has degree $d + 1$ (since $x \in P$ has no neighbor in $L$), every $z \in Z \setminus \{h, k\}$ has degree $d_G(z) \ge d + 2$ (as all edges $xT$ are present), and $h, k$ have degrees $d_G(h) - 1, d_G(k) - 1 \ge d + 1$. Moreover $a, b \notin M$ (else $|M(X)| < |M|$). Thus $M(X) = M$ and $C(X) = C_T + x\{a, b\} \cong C$.
- In $C_T$, $h$ and $k$ have core degree $r - 1$, every vertex of $Z \setminus \{h, k\}$ has core degree $d_C(z) \ge r$, and every vertex of $L \setminus \{x\}$ has core degree $d + 1$.
- If $r > d + 2$, then $h$ and $k$ are the **only** two vertices of $C_T$ having core degree $r - 1$ (since $d + 1 < r - 1$), while $C(X) \cong C$ has zero vertices of core degree $r - 1$. Hence $\{a, b\}$ must raise both $h$ and $k$, forcing $\{a, b\} = \{h, k\}$.
- If $r = d + 2$, can either $a$ or $b$ lie in $L \setminus \{x\}$? Suppose $a \in L \setminus \{x\}$; then $a$ rises to core degree $d + 2$, entering $Z(X)$, while every vertex of $Z \setminus \{h, k\}$ already lies in $Z(X)$. Since $Z(X)$ is independent (no safe edges), $a$ can have NO neighbor in $Z \setminus \{h, k\}$:
  - If $a \in P$: then $a$ has $d + 1 \ge 3$ neighbors in $Z$ (as $d \ge 2$), so $a$ has at least $(d + 1) - 2 \ge 1$ neighbor in $Z \setminus \{h, k\}$, impossible.
  - If $a \in L \setminus P$: because every neighbor of $h$ and $k$ is pure ($N_C(h), N_C(k) \subseteq P$ by Part 1), $a$ is adjacent to neither $h$ nor $k$; hence $a$ has zero neighbors in $Z$, forcing $d_{G[L]}(a) = d + 1 > d - 1 \ge \Delta(G[L])$, impossible.
  Thus $a, b \notin L \setminus \{x\}$, so $a, b \in Z$. Since $h$ and $k$ are the only two vertices of $Z$ having degree $r - 1 = d + 1$ in $C_T$ and $C(X) \cong C$ has $|Z|$ vertices of core degree $\ge r$, both $h$ and $k$ must be raised, forcing $\{a, b\} = \{h, k\}$.

Hence $X = G$ is the **unique** term in (1) lying in $\operatorname{supp}(f)$, giving $f(G) = 0$, contradiction. Therefore the sets $\{N_C(h) : h \in Z_{\min}\}$ are pairwise disjoint subsets of $P$, giving $|P| \ge r |Z_{\min}|$. $\square$

---

### Step 4. Proof of Theorem 4 and Corollary 5 ($\mathfrak{sl}_2$ Simultaneous $(q + 1)$-Unmasking)

Assume the hypotheses of Theorem 4 ($M, L, Z$ independent, $E(M, L) = \varnothing$, $d_C(h) \ge d + 2$ for all $h \in Z$). By the preliminaries, every graph $X \in \operatorname{supp}(f)$ on $V = V(G)$ has the same partition sizes $(q, s, |Z|)$, independent $M(X), L(X), Z(X)$, zero floor edges, and $C(X) \cong C$ (hence $d_{C(X)}(h) \ge d + 2$ for all $h \in Z(X)$).

1. **Proof of $E \Phi = 0$ (exact factorial normalization and complete recognition check):**
   Fix a partition $V = M_0 \sqcup L_0 \sqcup Z_0$ with $|M_0| = q$, $|L_0| = s$, $|Z_0| = |Z|$. For any multiset $\alpha$ of $q$ $d$-subsets of $Z_0$ and multiset $\beta$ of $s$ $(d+1)$-subsets of $Z_0$, let $X_{\alpha, \beta}$ denote a bipartite graph on $(M_0 \sqcup L_0, Z_0)$ whose $M_0$-neighborhood multiset is $\alpha$ and whose $L_0$-neighborhood multiset is $\beta$. Any two such choices differ by a permutation of $M_0$ and $L_0$, so $f(X_{\alpha, \beta})$ is well-defined by isomorphism invariance of $f$. Moreover, whenever $X_{\alpha, \beta} \in \operatorname{supp}(f)$, all $q$ vertices of $M_0$ have degree $d$ and all $s$ vertices of $L_0$ have degree $d + 1$, which by preservation of the degree histogram forces every vertex of $Z_0$ to have degree $\ge d + 2$, hence $M(X_{\alpha, \beta}) = M_0$, $L(X_{\alpha, \beta}) = L_0$, $Z(X_{\alpha, \beta}) = Z_0$, and $C(X_{\alpha, \beta}) \cong C$. Define $\Phi(a, b)$ as in Theorem 4.1 (bihomogeneous of degree $q$ in $a$ and $s$ in $b$, and nonzero since $f(G) > 0$).

   Fix any monomial $a^{\alpha'} b^{\beta'}$ of bidegree $(q + 1, s - 1)$, where $\alpha'$ has multiplicities $m_{\alpha'}(A)$ (support $\operatorname{supp}(\alpha')$) and $\beta'$ has multiplicities $m_{\beta'}(B)$. Writing $E = \sum_{|B| = d+1} \sum_{h' \in B} a_{B \setminus \{h'\}} \partial_{b_B}$, the contributions to $a^{\alpha'} b^{\beta'}$ correspond bijectively to pairs $(A, h')$ with $A \in \operatorname{supp}(\alpha')$ and $h' \in Z_0 \setminus A$ (taking $B = A \cup \{h'\}$, $\alpha = \alpha' - \{A\}$, $\beta = \beta' + \{B\}$). Using $\frac{m_{\beta' + \{B\}}(B)}{m_{\beta' + \{B\}}(B)!} = \frac{1}{m_{\beta'}(B)!}$ and $\frac{1}{m_{\alpha' - \{A\}}(A)!} = \frac{m_{\alpha'}(A)}{m_{\alpha'}(A)!}$, we obtain
   $$
   [a^{\alpha'} b^{\beta'}] (E \Phi) = \frac{1}{\prod_A m_{\alpha'}(A)! \, \prod_B m_{\beta'}(B)!} \sum_{A \in \operatorname{supp}(\alpha')} m_{\alpha'}(A) \sum_{h' \in Z_0 \setminus A} f\big(X_{\alpha' - \{A\},\; \beta' + \{A \cup \{h'\}\}}\big). \tag{2}
   $$
   If every summand on the right of (2) is zero, then $[a^{\alpha'} b^{\beta'}](E \Phi) = 0$ trivially. Otherwise, some term $(\alpha_0, \beta_0) = (\alpha' - \{A_0\}, \beta' + \{A_0 \cup \{h_0\}\})$ satisfies $X_{\alpha_0, \beta_0} \in \operatorname{supp}(f)$. Let $x_0 \in L_0$ have neighborhood $A_0 \cup \{h_0\}$ in $X_{\alpha_0, \beta_0}$, and form the labeled $(m - 1)$-edge card $R := X_{\alpha_0, \beta_0} - x_0 h_0$. In $R$:
   - $M' := M_0 \cup \{x_0\}$ has size $q + 1$, every vertex of $M'$ has degree $d$, and the $Z_0$-neighborhood multiset of $M'$ is $\alpha'$;
   - $L' := L_0 \setminus \{x_0\}$ has size $s - 1$, every vertex of $L'$ has degree $d + 1$, and the $Z_0$-neighborhood multiset of $L'$ is $\beta'$;
   - every $z \in Z_0 \setminus \{h_0\}$ has degree $d_R(z) \ge d + 2$, while $h_0$ has degree $d_R(h_0) = d_{X_{\alpha_0, \beta_0}}(h_0) - 1 \ge d + 1$ and has at least $d_{C(X_{\alpha_0, \beta_0})}(h_0) - 1 \ge d + 1 \ge 2$ neighbors in $L'$.

   We claim that **every** completion $X = R + e' \in \operatorname{supp}(f)$ has $e' = u h'$ with $u \in M'$ and $h' \in Z_0 \setminus N_R(u)$ (and $Z(X) = Z_0$):
   - $e'$ cannot be disjoint from $M'$: otherwise all $q + 1$ vertices of $M'$ remain at degree $d$, giving $|M(X)| \ge q + 1 > q$, impossible.
   - $e'$ cannot have both endpoints in $M'$: otherwise those two vertices rise to degree $d + 1$ and become adjacent in $L(X)$, contradicting $L(X)$ independent.
   - $e'$ cannot join $u \in M'$ to $y \in L'$: otherwise $u$ enters $L(X)$ and $y$ rises to degree $d + 2$, entering $Z(X)$, while all $d + 1$ neighbors of $y$ in $Z_0$ lie in $Z(X)$ except possibly $h_0$ (if $d_R(h_0) = d + 1$); since $d + 1 \ge 2$, $y$ retains at least $(d + 1) - 1 = d \ge 1$ neighbor in $Z_0 \setminus \{h_0\} \subseteq Z(X)$, creating a safe edge and contradicting $Z(X)$ independent.
   - Thus $e' = u h'$ with $u \in M'$ and $h' \in Z_0 \setminus N_R(u)$. Moreover, if $d_R(h_0) = d + 1$ then $h'$ must equal $h_0$ (else $h_0$ remains at degree $d + 1$, entering $L(X)$ with $\ge d + 1 \ge 2$ neighbors in $L' \subseteq L(X)$, contradicting $L(X)$ independent), so in all cases $Z(X) = Z_0$.

   For every $u \in M'$ (say with $N_R(u) = A$) and every $h' \in Z_0 \setminus A$, the graph $R + u h'$ is bipartite between $(M' \setminus \{u\}) \sqcup (L' \cup \{u\})$ and $Z_0$ with neighborhood multisets $(\alpha' - \{A\},\; \beta' + \{A \cup \{h'\}\})$, hence is isomorphic to $X_{\alpha' - \{A\},\; \beta' + \{A \cup \{h'\}\}}$ (note that any choice violating $h' = h_0$ when $d_R(h_0) = d + 1$ simply gives $f = 0$). Because $M'$ contains exact count $m_{\alpha'}(A)$ distinct vertices $u$ with $N_R(u) = A$, the exact edge-deck equation $\sum_{X \supset R} f(X) = 0$ equals precisely the inner double sum of (2)! Thus $[a^{\alpha'} b^{\beta'}](E \Phi) = 0$ for every $(\alpha', \beta')$, proving $E \Phi = 0$.

2. **Proof of (MU) via bounded active degree ($\mathfrak{sl}_2$ Fischer inner product):**
   Write $E = a^\top W \nabla_b = \sum_{A, B} W_{A, B} a_A \partial_{b_B}$, where $W_{A, B} = \mathbf{1}_{A \subset B}$ is the inclusion matrix of $d$-subsets into $(d+1)$-subsets of $Z_0$, of rank $t := \operatorname{rank}(W)$. Choose invertible real matrices $P, Q$ so that $(P^{-1})^\top W Q^\top = \begin{pmatrix} I_t & 0 \\ 0 & 0 \end{pmatrix}$. Under the invertible linear changes of variables $\tilde{a} = P a$ and $\tilde{b} = Q b$, the chain rule gives $\nabla_b = Q^\top \nabla_{\tilde{b}}$, transforming $E$ into
   $$
   E = \tilde{a}^\top (P^{-1})^\top W Q^\top \nabla_{\tilde{b}} = \sum_{\ell = 1}^t x_\ell \partial_{y_\ell}, \qquad x_\ell := \tilde{a}_\ell,\quad y_\ell := \tilde{b}_\ell \quad (1 \le \ell \le t),
   $$
   with the remaining variables $\tilde{a}_{> t}, \tilde{b}_{> t}$ passive (absent from $E$). Expanding $\Phi$ as a polynomial in the active variables $(x_1, \dots, x_t, y_1, \dots, y_t)$ with coefficients in $\mathbb{R}[\tilde{a}_{>t}, \tilde{b}_{>t}]$, each coefficient of a passive monomial satisfies $E(\cdot) = 0$ independently, and decomposing it further into bihomogeneous components $\Psi$ of active $x$-degree $p$ (necessarily $p \le q$) and active $y$-degree $j$, each component $\Psi$ satisfies $E \Psi = 0$ separately because $E$ maps $(p, j) \mapsto (p + 1, j - 1)$.

   Equip $\mathbb{R}[x_1, \dots, x_t, y_1, \dots, y_t]$ with the Fischer inner product $\langle x^\mu y^\nu, x^{\mu'} y^{\nu'} \rangle = \delta_{\mu \mu'} \delta_{\nu \nu'} \mu! \nu!$, under which $x_\ell^* = \partial_{x_\ell}$ and $\partial_{y_\ell}^* = y_\ell$. Hence $F_0 := E^* = \sum_{\ell=1}^t y_\ell \partial_{x_\ell}$ satisfies $F_0^* = E$ and $[E, F_0] = \sum_{\ell=1}^t (x_\ell \partial_{x_\ell} - y_\ell \partial_{y_\ell}) = (\deg_x - \deg_y) I$. From $E \Psi = 0$:
   $$
   0 \le \|F_0 \Psi\|^2 = \langle \Psi, E F_0 \Psi \rangle = \langle \Psi, (E F_0 - F_0 E) \Psi \rangle = (p - j) \|\Psi\|^2.
   $$
   Thus every nonzero component $\Psi$ has active $y$-degree $j \le p \le q$. Consequently $\Phi$ has total degree at most $q$ in $y_1, \dots, y_t$, so every $(q + 1)$-fold derivative in $\operatorname{span}\{\partial_{y_1}, \dots, \partial_{y_t}\}$ annihilates $\Phi$.

   Finally, multiplying $(P^{-1})^\top W Q^\top = \begin{pmatrix} I_t & 0 \\ 0 & 0 \end{pmatrix}$ on the left by $P^\top$ shows that $W Q^\top = P^\top \begin{pmatrix} I_t & 0 \\ 0 & 0 \end{pmatrix}$ has zeros in all columns $k > t$. Hence for any $d$-subset $A \subseteq Z_0$,
   $$
   \mathcal{D}_A = \sum_{B \supset A} \partial_{b_B} = (W \nabla_b)_A = (W Q^\top \nabla_{\tilde{b}})_A = \sum_{k = 1}^t P_{k, A} \partial_{y_k} \in \operatorname{span}\{\partial_{y_1}, \dots, \partial_{y_t}\}.
   $$
   Therefore $\mathcal{D}_{A_1} \cdots \mathcal{D}_{A_{q+1}} \Phi = 0$ for all $d$-subsets $A_1, \dots, A_{q+1} \subseteq Z_0$, proving (MU).

   Moreover, whenever $s \ge q + 1$, expanding $\mathcal{D}_{A_1} \cdots \mathcal{D}_{A_{q+1}} = \sum_{h_1 \in Z_0 \setminus A_1} \cdots \sum_{h_{q+1} \in Z_0 \setminus A_{q+1}} \partial_{b_{A_1 \cup \{h_1\}}} \cdots \partial_{b_{A_{q+1} \cup \{h_{q+1}\}}}$, for any fixed multiset pair $(\alpha_G, \beta_{\text{res}})$ of bidegree $(q, s - q - 1)$ and any ordered tuple $(h_1, \dots, h_{q+1})$ with $\beta := \beta_{\text{res}} + \{\!\{A_1 \cup \{h_1\}, \dots, A_{q+1} \cup \{h_{q+1}\}\}\!\}$, differentiating $b^\beta$ multiplies by $\prod_B \frac{m_\beta(B)!}{m_{\beta_{\text{res}}}(B)!}$, which cancels the denominator $\prod_B m_\beta(B)!$ in $\Phi$ down to $\prod_B m_{\beta_{\text{res}}}(B)!$. Extracting $[a^{\alpha_G} b^{\beta_{\text{res}}}](\mathcal{D}_{A_1} \cdots \mathcal{D}_{A_{q+1}} \Phi) = 0$ therefore yields the exact unweighted sum identity:
   $$
   \sum_{h_1 \in Z_0 \setminus A_1} \cdots \sum_{h_{q+1} \in Z_0 \setminus A_{q+1}} f\Big(X_{\alpha_G,\; \beta_{\text{res}} + \{\!\{A_1 \cup \{h_1\}, \dots, A_{q+1} \cup \{h_{q+1}\}\}\!\}}\Big) = 0. \tag{3}
   $$

3. **Proof of Part 2 (Few-minimum-row closure, $q < r$):**
   Suppose $q = |M| < r = \min_{h \in Z} d_C(h)$. Fix a labeled copy of $G$ with $Z(G) = Z_0$ and multiset pair $(\alpha_G, \beta_G)$ (so $f(X_{\alpha_G, \beta_G}) = f(G) > 0$). Choose $h \in Z_{\min}$ ($d_C(h) = r \ge q + 1$, so in particular $s = |L| \ge r \ge q + 1$), pick $q + 1$ distinct low vertices in $N_G(h) \cap L$ with neighborhoods $B_1, \dots, B_{q+1} \in \beta_G$ (counted with multiplicity if repeated rows occur), and set $A_i := B_i \setminus \{h\}$ ($1 \le i \le q + 1$) and $\beta_{\text{res}} := \beta_G - \{\!\{B_1, \dots, B_{q+1}\}\!\}$.

   In $\beta_{\text{res}}$, the vertex $h$ has residual core degree $r - (q + 1)$ (since $h \notin A_i$ for every $i$). For any tuple $(h_1, \dots, h_{q+1})$ giving a nonzero term in (3), the completed graph has core isomorphic to $C$, so every vertex of $Z_0$ must finish with core degree at least $r$. Because only $q + 1$ incidences are added across the $q + 1$ rows $A_i \cup \{h_i\}$, **all $q + 1$ added vertices $h_1, \dots, h_{q+1}$ must equal $h$**. Thus $(h, \dots, h)$ is the **unique** nonzero term in (3), yielding $f(G) = 0$, contradiction.

4. **Proof of Part 3 (Multi-pivot unique-shadow closure) and Corollary 5:**
   - **Proof of Part 3:** Let $B_1, \dots, B_{q+1}$ be the neighborhoods of the $q + 1$ pairwise distinct chosen low vertices $x_1, \dots, x_{q+1}$ (so $s \ge q + 1$), with $x_i \in S_{h^{(i)}}$, $A_i := B_i \setminus \{h^{(i)}\}$, and $\beta_{\text{res}} := \beta_G - \{\!\{B_1, \dots, B_{q+1}\}\!\}$. For any tuple $(h_1, \dots, h_{q+1}) \in \prod_{i=1}^{q+1} (Z_0 \setminus A_i)$, put $\beta := \beta_{\text{res}} + \{\!\{A_1 \cup \{h_1\}, \dots, A_{q+1} \cup \{h_{q+1}\}\}\!\}$. Because replacing $B_i = A_i \cup \{h^{(i)}\}$ with $A_i \cup \{h_i\}$ leaves every incidence in $A_i$ unchanged, the core degree of every vertex $z \in Z_0$ in $\beta$ is exactly
     $$
     d_\beta(z) = d_{\beta_G}(z) - t_z + \big|\{i : h_i = z\}\big|,
     $$
     where $t_z := 0$ for $z \notin Z_{\min}$. Whenever $X_{\alpha_G, \beta} \in \operatorname{supp}(f)$, its core is isomorphic to $C$, so $d_\beta(z) \ge r$ for every $z \in Z_0$. In particular, for every $h \in Z_{\min}$ ($d_{\beta_G}(h) = r$), we must have $|\{i : h_i = h\}| \ge t_h$. Summing over $h \in Z_{\min}$ gives
     $$
     q + 1 \ge \sum_{h \in Z_{\min}} \big|\{i : h_i = h\}\big| \ge \sum_{h \in Z_{\min}} t_h = q + 1,
     $$
     forcing equality $|\{i : h_i = h\}| = t_h$ for every $h \in Z_{\min}$ (and $|\{i : h_i = z\}| = 0$ for every $z \notin Z_{\min}$). By hypothesis, every such balanced reassignment restoring $C$ produces a graph isomorphic to $G$, hence contributes $f(G) > 0$. Since the original tuple $(h^{(1)}, \dots, h^{(q+1)})$ itself is included and contributes $f(G) > 0$, the left-hand side of (3) is a strictly positive integer multiple of $f(G)$, contradicting (3).

   - **Proof of Corollary 5:** Assume for contradiction that some $x \in L$ is adjacent to two distinct vertices $h, k \in Z_{\min}$. Apply the unmasked two-cut star-fiber identity (L2) of `STAR_FIBER_ERC.md` Theorem 1 at $x \in L$, $K = G - x$, and $T = N_G(x) \setminus \{h, k\}$. Let $X = K + x(T \cup \{a, b\}) \in \operatorname{supp}(f)$ ($a \ne b \in V(K) \setminus T$), and put $C_T := (C - x) + xT$.
     - As in Step 3 Part 2, in $K + xT$ every $m \in M$ has degree $d$, every $y \in L \setminus \{x\}$ has degree $d + 1$, every $z \in Z \setminus \{h, k\}$ has degree $d_G(z) \ge d + 2$, and $h, k$ have degrees $d_G(h) - 1, d_G(k) - 1 \ge d + 1$. Thus $a, b \notin M$ (else $|M(X)| < |M|$), giving $M(X) = M$ and $C(X) = C_T + x\{a, b\} \cong C$.
     - In $C_T$, $h$ and $k$ have core degree $r - 1$, every $z \in Z \setminus \{h, k\}$ has core degree $d_C(z) \ge r$, and every $y \in L \setminus \{x\}$ has core degree $d + 1$.
     - If $r > d + 2$, then $h$ and $k$ are the only two vertices of $C_T$ of core degree $r - 1$, whereas $C(X) \cong C$ has none, forcing $\{a, b\} = \{h, k\}$.
     - Now suppose $r = d + 2$, and suppose one of $a, b$ — say $a$ — lies in $L \setminus \{x\}$. Then $a$ rises to core degree $d + 2$, so $a \in Z(X)$. Since $Z \setminus \{h, k\} \subseteq Z(X)$ and $Z(X)$ is independent, $a$ has no neighbor in $Z \setminus \{h, k\}$, hence $N_G(a) \subseteq \{h, k\}$.
       - If $d \ge 2$, then $|N_G(a)| = d + 1 \ge 3 > 2 = |\{h, k\}|$, contradiction.
       - If $d = 1$, then $r = 3$, $T = \varnothing$, and $|N_G(a)| = 2$, forcing $N_G(a) = \{h, k\}$. Neither $h$ nor $k$ can lie in $Z(X)$ (else $ah$ or $ak$ would be a safe edge in $Z(X)$), so both $h$ and $k$ must remain at degree $2$ in $X$ (entering $L(X)$). This forces $d_G(h) = d_G(k) = 3$ (so $N_G(h) \cap M = N_G(k) \cap M = \varnothing$, as $d_C(h) = d_C(k) = 3$) and $b \notin \{h, k\}$; moreover $b$ must also raise a vertex of $L \setminus \{x\}$ into $Z(X)$ (otherwise $|Z(X)| = |Z| - 1 < |Z|$), so $b \in L \setminus \{x\}$ and symmetrically $N_G(b) = \{h, k\}$. Together with $N_G(x) = \{h, k\}$, the three vertices $x, a, b$ exhaust all $3$ neighbors of both $h$ and $k$, so $\{h, k, x, a, b\}$ induces an isolated $K_{2, 3}$ component of $G$ (which is already impossible if $G$ is connected, since $M \ne \varnothing$). Even if $G$ is disconnected, $\{a, b\} = N_G(h) \setminus \{x\}$ is uniquely determined, and swapping $\{h, k\} \leftrightarrow \{a, b\}$ inside this isolated $K_{2, 3}$ component (fixing all other vertices of $V$) gives an isomorphism $K + x\{a, b\} \cong G$, hence $f(K + x\{a, b\}) = f(G) > 0$.
     - Otherwise $a, b \notin L \setminus \{x\}$, so $a, b \in Z$; since $C(X) \cong C$ has $|Z|$ vertices of core degree $\ge r$ and only $Z \setminus \{h, k\}$ attain core degree $\ge r$ in $C_T$, both $h$ and $k$ must be raised, forcing $\{a, b\} = \{h, k\}$ ($X = G$).

     In every case, every completion $X \in \operatorname{supp}(f)$ in (L2) is isomorphic to $G$ (contributing $f(G) > 0$, either once or twice), contradicting (L2). $\square$
