# Zero-Floor Orbit-Load Contiguity, Exact Box 1 Equivalence, and Unmasked Link/Multigraph Closure in Pure Bipartite Box 2A

Research note · 17 December 2026 · Three unrestricted general ERC theorems closing (1) the entire degree-gap-at-$(d+1)$ regime down to $\delta(C) \ge d + 2$ via universal zero-floor $\operatorname{Aut}(C)$-orbit load contiguity, (2) all-$d$ pure bipartite Box 2A link-unmasking, unconditional disjointness, regular closure, and hypergraph `MINSTAR`/multiplicity shift, and (3) the full unmasked multigraph edge-down bridge for $d = 1$ pure bipartite Box 2A.

---

## 1. Setup and Main Theorems

Let $G$ be a finite simple isolate-free graph with $m = |E(G)| \ge 4$ edges, $n = |V(G)|$ vertices, and minimum degree $d = \delta(G) \ge 1$. Partition $V(G)$ into
$$
M = \{v : d_G(v) = d\}, \qquad L = \{v : d_G(v) = d + 1\}, \qquad Z = \{v : d_G(v) \ge d + 2\},
$$
and put $C := G - M$, $q := |M|$, $s := |L|$, $t := d q$. For each $v \in V(C)$, write $a_G(v) := |N_G(v) \cap M|$ for its **attachment load** and $d_C(v)$ for its **core degree** (so $d_G(v) = d_C(v) + a_G(v)$). Call an edge **floor** if it joins $M$ to $L$, **selected** if it joins $M$ to $Z$, and **safe** if it joins $Z$ to $Z$.

### Theorem 1 (Universal Zero-Floor $\operatorname{Aut}(C)$-Orbit Load Contiguity & Exact Box 1 Equivalence — All $d \ge 1$)
Let $G$ be any finite simple isolate-free graph with $m \ge 4$ and **zero floor edges** ($E(M, L) = \varnothing$; safe edges and $L \ne \varnothing$ are permitted). Suppose $G$ admits a nonisomorphic edge-deck rival $H$.
1. **(Common core & canonical orbit loads for $t \ge 2$)** $M(G)$ and $M(H)$ are independent and $C_H \cong C_G =: C$ (with $C \ne \varnothing$). Whenever $t = d|M| \ge 2$, fix a reference copy $C_0 \cong C$; for every $\operatorname{Aut}(C_0)$-orbit $\mathcal{O} \subseteq V(C_0)$ (canonically identified with $\mathcal{O}(G) := \phi_G(\mathcal{O}) \subseteq V(C_G)$ and $\mathcal{O}(H) := \phi_H(\mathcal{O}) \subseteq V(C_H)$ via any isomorphisms $\phi_G : C_0 \xrightarrow{\sim} C_G$, $\phi_H : C_0 \xrightarrow{\sim} C_H$, independent of the choice of isomorphism), the **orbit-load histogram**
   $$
   h_{\mathcal{O}}(k) := \big|\{v \in \mathcal{O} : a(v) = k\}\big| \qquad (k \ge 0)
   $$
   is identical in $G$ and $H$, and its support $\{k \ge 0 : h_{\mathcal{O}}(k) > 0\}$ is **contiguous starting at $0$**:
   $$
   \{k \ge 0 : h_{\mathcal{O}}(k) > 0\} = \{0, 1, \dots, k_{\max}(\mathcal{O})\}.
   $$
2. **(Corollary 1a — Zero-floor core floor)** If $t = d|M| \ge 2$, then $\delta(C) \ge d + 1$.
3. **(Corollary 1b — Exact Box 1 / Degree-Gap Equivalence, all $t \ge 1$)** If $L(G) = \varnothing$ (no vertex of degree $d + 1$, which implies $E(M, L) = \varnothing$ vacuously, for **every** $d \ge 1$ and **every** $t \ge 1$ including $t = 1$), then necessarily $C \ne \varnothing$ and **$\delta(C) \ge d + 2$**. Conversely, $\delta(C) \ge d + 2$ implies $L(G) = \varnothing$ (and $E(M, L) = \varnothing$). Consequently, for every surviving rival pair $(G, H)$,
   $$
   L(G) = \varnothing \iff \delta(C) \ge d + 2,
   $$
   reducing the entire degree-gap-at-$(d+1)$ regime unconditionally to `GENERAL_HIGH_CORE_ERC.md`.
4. **(Corollary 1c — Localization of non-intrinsic separation)** If $t \ge 2$, any vertex $h \in Z$ with $d_C(h) = d + 1$ must lie in a non-trivial $\operatorname{Aut}(C)$-orbit of core degree $d + 1$ containing at least one vertex of load $0$ (in $L$) and at least one vertex of load $1$ (in $Z$).

### Theorem 2 (All-$d$ Pure Bipartite Box 2A Link-Unmasking, Unconditional Disjointness, and Hypergraph `MINSTAR`)
Let $G$ be a finite simple isolate-free graph with $m \ge 4$ (connected **or disconnected**) in the **pure bipartite Box 2A regime**:
1. $M, L, Z$ are all independent and $E(M, L) = \varnothing$;
2. every $h \in Z$ has core degree $d_C(h) \ge d + 2$.

Let $\mathcal{B}$ be the $(d + 1)$-uniform multihypergraph on $Z_0$ ($|Z_0| = |Z|$) whose hyperedge multiset $\beta_G$ consists of the neighborhoods of $L$ in a fixed labeled copy of $G$ on $V = M_0 \sqcup L_0 \sqcup Z_0$ (identifying any hyperedge multiset $\beta$ of size $s$ on $Z_0$ with its $(d+1)$-uniform multihypergraph $\mathcal{B}(\beta)$), with minimum degree $r := \min_{h \in Z_0} d_{\mathcal{B}}(h) \ge d + 2$, $Z_{\min} := \{h \in Z_0 : d_{\mathcal{B}}(h) = r\}$, $L_{\mathcal{B}} := \{h \in Z_0 : d_{\mathcal{B}}(h) = r + 1\}$, and fixed $M$-neighborhood multiset $\alpha_G$. Let $\Phi(a, b)$ be the factorial-normalized rival polynomial of `BOX2A_OPERATOR_CLOSURE.md` Theorem 4.1, and let $F_{\mathcal{B}}(b) := \big(\prod_A m_{\alpha_G}(A)!\big) [a^{\alpha_G}] \Phi(a, b)$. If $G$ admits a nonisomorphic edge-deck rival $H$, then:
1. **(Unmasked $(d - 1)$-link down-operator)** For every $(d - 1)$-subset $R \subset Z_0$, both $D_R \Phi = 0$ (where $D_R = \sum_{z \in Z_0 \setminus R} \partial_{a_{R \cup \{z\}}}$) and $[D_R, E] = 2 D_{\mathcal{B}, R}$ hold, yielding
   $$
   D_{\mathcal{B}, R} F_{\mathcal{B}} = 0, \qquad D_{\mathcal{B}, R} := \sum_{\substack{\{u, v\} \subseteq Z_0 \setminus R \\ u \ne v}} \partial_{b_{R \cup \{u, v\}}}. \tag{H2}
   $$
2. **(Unconditional disjointness & regular core closure — all $d \ge 1$, no connectedness hypothesis)** No hyperedge $B \in \mathcal{B}$ contains two distinct vertices of $Z_{\min}$. In particular, if $\mathcal{B}$ is **$r$-regular** ($Z_{\min} = Z_0$), then $G$ is **unconditionally edge-reconstructible**.
3. **(Hypergraph Core `MINSTAR`, multiplicity shift, and local $L_{\mathcal{B}}$ bounds)** For every $h \in Z_{\min}$, every hyperedge $B \in \beta_G$ containing $h$ (with multiplicity $\mu := m_{\mathcal{B}}(B) \ge 1$), and every $k \in B \setminus \{h\}$:
   - putting $R := B \setminus \{h, k\}$, the single-site exchange at $k$ is unmasked:
     $$
     \sum_{w \in Z_0 \setminus (R \cup \{h\})} f\big(X_{\alpha_G,\; (\beta_G - \{B\}) + \{R \cup \{h, w\}\}}\big) = 0; \tag{H1-Star}
     $$
   - $k \notin Z_{\min}$, and there exists $w \in Z_0 \setminus B$ such that **$d_{\mathcal{B}}(w) = d_{\mathcal{B}}(k) - 1$ AND $m_{\mathcal{B}}\big((B \setminus \{k\}) \cup \{w\}\big) = \mu - 1$**;
   - in particular, no parallel hyperedge ($\mu \ge 2$) incident to $Z_{\min}$ contains any vertex of $L_{\mathcal{B}}$; no vertex $k \in L_{\mathcal{B}}$ shares hyperedges with three distinct vertices of $Z_{\min}$; and no twin-pair of hyperedges $R \cup \{h, k\}, R \cup \{u, k\}$ ($h \ne u \in Z_{\min}$, $k \in L_{\mathcal{B}}$, $R \subseteq Z_0 \setminus \{h, u, k\}$, $|R| = d - 1$) exists in $\mathcal{B}$.

### Theorem 3 ($d = 1$ Pure Bipartite Box 2A — Full Unmasked Multigraph Edge-Down Closure)
Under the hypotheses of Theorem 2 with **$d = 1$**, $\mathcal{B}$ is a loopless multigraph on $Z_0$ with $\delta(\mathcal{B}) = r \ge 3$ and fixed leaf-load vector $\ell : Z_0 \to \mathbb{Z}_{\ge 0}$ ($\sum_z \ell(z) = q = |M|$), satisfying the full unmasked multigraph edge-down equation
$$
D_{\mathcal{B}} F_{\mathcal{B}} = 0, \qquad D_{\mathcal{B}} := \sum_{\{u, v\} \in \binom{Z_0}{2}} \partial_{b_{\{u, v\}}}. \tag{M1}
$$
If $G$ admits a nonisomorphic edge-deck rival $H$, then:
1. **(Multigraph `MINPATH_PARITY`)** Let $\rho(\mathcal{B})$ be the minimum length of a simple path in $\mathcal{B}$ between two distinct vertices of $M_{\mathcal{B}} := Z_{\min}$ whose internal vertices all lie in $L_{\mathcal{B}}$ ($\rho(\mathcal{B}) = \infty$ if none exists). Then $\rho(\mathcal{B}) \in \{3, 5, 7, \dots\} \cup \{\infty\}$ is **odd**, **fork-free** (no two distinct shortest $(r, r + 1)$-bridge paths share their first edge $u_0 u_1$ and end at distinct vertices of $M_{\mathcal{B}}$), and every edge on a shortest $(r, r + 1)$-bridge path has **multiplicity $1$**.
2. **(Simple-at-$M_{\mathcal{B}}$ packing & bidegreed order lower bound)** If no edge incident to $M_{\mathcal{B}}$ has multiplicity $\ge 2$ (which holds **automatically** whenever $\mathcal{B}$ is $\{r, r + 1\}$-bidegreed, by Theorem 2.3), then for every $u \in M_{\mathcal{B}}$:
   - **Core Minimum-Star Packing:** $|N_{\mathcal{B}}(u) \cap V_k(\mathcal{B})| \le |V_{k - 1}(\mathcal{B}) \setminus (N_{\mathcal{B}}(u) \cup \{u\})|$ for all $k \ge r + 1$; in particular, $|M_{\mathcal{B}}| \ge r + 1$ whenever $\mathcal{B}$ is $\{r, r + 1\}$-bidegreed.
   - **Bidegreed multiplicity & order wall:** If $\mathcal{B}$ is connected and $\{r, r + 1\}$-bidegreed, then every edge of $\mathcal{B}$ has multiplicity $\le 2$, every edge inside $P := L_{\mathcal{B}} \setminus N_{\mathcal{B}}(M_{\mathcal{B}})$ has multiplicity $1$, and whenever $\rho(\mathcal{B}) \ge 5$,
     $$
     |Z| \ge \left(1 + r + r \left\lceil \frac{r}{2} \right\rceil\right) |M_{\mathcal{B}}| \ge \left(1 + r + r \left\lceil \frac{r}{2} \right\rceil\right)(r + 1)
     $$
     (improving to $|Z| \ge (1 + r + r^2)(r + 1)$ if $\mathcal{B}$ is simple).
3. **(Unmasked all-isomorphic completion closure)** For every edge $e \in E(\mathcal{B})$, there must exist an alternative pair $e' \in \binom{Z_0}{2} \setminus \{e\}$ restoring the multigraph isomorphism class of $\mathcal{B}$ (in particular matching the residual endpoint degree pair and satisfying $m_{\mathcal{B} - e}(e') = m_{\mathcal{B}}(e) - 1$) such that the resulting full graph $X_{\alpha_G, (\beta_G - \{e\}) + \{e'\}}$ is **not isomorphic** to $G$.

*(Finite empirical coverage: (i) adding Theorem 1 and safe-edge all-isomorphic completion closure to `STAR_FIBER_ERC.md` closes **`9,373 / 9,373` (`100.00%`)** of all connected non-bidegreed `MINSTAR` graphs on $4 \le n \le 8$ vertices (`exp8_close_6_survivors.py`); (ii) the core-only conditions of Theorems 2–3 alone close **`31,149 / 31,149` (`100.00%`)** of all connected simple graphs on $|Z| = 4..8$ and all connected loopless multigraphs on $|Z| = 4$ ($\mu \le 3$) and $|Z| = 5$ ($\mu \le 2$) with $\delta(\mathcal{B}) \ge 3$ (`exp9_search_b_box2a.py`).)*

---

## 2. Proofs

Assume $H \not\cong G$ is a finite simple graph with $\mathcal{ED}(H) = \mathcal{ED}(G)$ ($G$ isolate-free, $m \ge 4$). As in `MINPATH_PARITY_ERC.md` Step 1 and `BOX2A_OPERATOR_CLOSURE.md` §2, $H$ is isolate-free with the exact same vertex count $n$, edge count $m$, degree histogram, and edge-degree-pair multiset $\#(i, j)$ ($i \le j$) as $G$. In particular $\delta(H) = d \ge 1$, $|M_H| = |M| = q$, $|L_H| = |L| = s$, $|Z_H| = |Z|$, and zero floor edges ($\#(d, d+1) = 0$) or absence of $M$–$M$, $L$–$L$, or $Z$–$Z$ edges holds in $H$ whenever it holds in $G$. Let $f(X) := \frac{\mathbf{1}_{\mathcal{L}(G)}(X)}{|\mathcal{L}(G)|} - \frac{\mathbf{1}_{\mathcal{L}(H)}(X)}{|\mathcal{L}(H)|}$ on $V := V(G)$, satisfying $\sum_{X \supset R,\; |E(X)| = m} f(X) = 0$ for every $(m - 1)$-edge graph $R$ on $V$.

---

### Step 1. Proof of Theorem 1 (Universal Zero-Floor Orbit-Load Contiguity & Box 1 Equivalence)

Assume $E(M, L) = \varnothing$. By `STAR_FIBER_ERC.md` Theorem 2 at $t = 0$, $M(G)$ is independent (for any $u \in M(G)$, $W_{d - 1}(G - u) = N_G(u) \cap M(G)$ has $a_{d-1} = b_{d-1}$, so $2 a_{d-1} \le b_{d-1}$ forces $a_{d-1} = 0$). Since $\#(d, d) = 0$ is a deck invariant, $M(H)$ is also independent. Since $d \ge 1$ and $M \ne \varnothing$, every vertex of $M$ sends all $d$ of its edges to $Z$ (so $Z \ne \varnothing$ and $C \ne \varnothing$); let $E(A) := E_G(M, Z)$ be the set of $t = d|M| \ge 1$ selected edges of $G$ (and similarly for $H$). Both $G$ and $H$ have zero edges of type $(d, d)$ or $(d, d+1)$.

Consider any edge-deleted card $R \in \mathcal{ED}(G) = \mathcal{ED}(H)$ containing a vertex of degree $d - 1$ (i.e. $n_{d - 1}(R) \ge 1$). Deleting an edge inside $C = L \cup Z$ leaves every vertex at degree $\ge (d + 1) - 1 = d$, so $n_{d-1}(R) \ge 1$ occurs **if and only if** $R = G - u_0 z$ for a selected edge $u_0 z \in E(A)$ ($u_0 \in M, z \in Z$). In such a card $R$:
- $u_0$ is the unique vertex of degree $d - 1$;
- $M \setminus \{u_0\}$ is the exact set of vertices of degree $d$ (because every $x \in L$ keeps degree $d + 1$, every $z' \in Z \setminus \{z\}$ keeps degree $\ge d + 2$, and $z \in Z$ drops to degree $d_G(z) - 1 \ge d + 1$);
- hence $V_{\le d}(R) = M$ and $V_{\ge d+1}(R) = V(C)$ canonically!

Deleting $V_{\le d}(R)$ from any such card recovers $C$ canonically, proving $C_H \cong C_G =: C$. Fix a reference copy $C_0 \cong C$. For every $\operatorname{Aut}(C_0)$-orbit $\mathcal{O}_0 \subseteq V(C_0)$ and any copy $C' \cong C_0$, the image $\mathcal{O}(C') := \phi(\mathcal{O}_0)$ is independent of the choice of isomorphism $\phi : C_0 \xrightarrow{\sim} C'$ (because any two isomorphisms differ by an element of $\operatorname{Aut}(C_0)$, which stabilizes $\mathcal{O}_0$). Therefore, for every selected card $R = G - e$ ($e \in E(A)$), the vertex subset $\mathcal{O}(R) := \mathcal{O}(R[V_{\ge d+1}(R)])$ and the card-loads $a_R(v) := |N_R(v) \cap V_{\le d}(R)|$ ($v \in \mathcal{O}(R)$) are canonical isomorphism invariants of the unlabeled card $R$.

1. **Deck invariance of orbit-load histograms for $t \ge 2$:**
   Fix an $\operatorname{Aut}(C_0)$-orbit $\mathcal{O}$ and write $h_{\mathcal{O}}(k) := |\{v \in \mathcal{O}(G) : a_G(v) = k\}|$ and $h_{\mathcal{O}}^{(R)}(k) := |\{v \in \mathcal{O}(R) : a_R(v) = k\}|$. Summing $h_{\mathcal{O}}^{(G - e)}(k)$ over all $t$ selected edges $e = u_0 z \in E(A)$:
   - if $z \in \mathcal{O}$ has $a_G(z) = k$, $h_{\mathcal{O}}^{(G-e)}(k) = h_{\mathcal{O}}(k) - 1$ (this occurs $k \, h_{\mathcal{O}}(k)$ times);
   - if $z \in \mathcal{O}$ has $a_G(z) = k + 1$, $h_{\mathcal{O}}^{(G-e)}(k) = h_{\mathcal{O}}(k) + 1$ (this occurs $(k + 1) h_{\mathcal{O}}(k + 1)$ times);
   - otherwise $h_{\mathcal{O}}^{(G-e)}(k) = h_{\mathcal{O}}(k)$.

   Summing over all $t$ selected cards gives the exact deck-determined identity
   $$
   \sum_{e \in E(A)} h_{\mathcal{O}}^{(G - e)}(k) = (t - k) h_{\mathcal{O}}(k) + (k + 1) h_{\mathcal{O}}(k + 1) \qquad (k \ge 0). \tag{1}
   $$
   First verify that $h_{\mathcal{O}}(t)$ is deck-determined when $t \ge 2$ (and $h_{\mathcal{O}}(k) = 0$ for all $k > t$, since $\sum_{v \in V(C)} a(v) = t$):
   - If $d \ge 2$, every $v \in V(C)$ has $a(v) \le |M| = t/d \le t/2 < t$, so $h_{\mathcal{O}}(t) = 0$ in both $G$ and $H$.
   - If $d = 1$ (so $|M| = t \ge 2$), let $S_{\mathcal{O}} := \sum_{v \in \mathcal{O}} a(v)$ be the total load on $\mathcal{O}$. Summing $\sum_{v \in \mathcal{O}(G-e)} a_{G-e}(v)$ over all $t$ selected cards yields $t S_{\mathcal{O}} - S_{\mathcal{O}} = (t - 1) S_{\mathcal{O}}$; since $t - 1 \ge 1$, $S_{\mathcal{O}}$ is identical in $G$ and $H$. Now $h_{\mathcal{O}}(t) \in \{0, 1\}$, and $h_{\mathcal{O}}(t) = 1$ implies $S_{\mathcal{O}} = t$ (all $t$ leaves attach to a single vertex of $\mathcal{O}$). Since every vertex of $\mathcal{O}$ has the same core degree $c_{\mathcal{O}}$, when $S_{\mathcal{O}} = t$ we have $h_{\mathcal{O}}(t) = 1$ if and only if $\#(1, c_{\mathcal{O}} + t) = t$ (if $h_{\mathcal{O}}(t) = 0$ while $S_{\mathcal{O}} = t$, every leaf hits a vertex of $\mathcal{O}$ of load $\le t - 1$, giving total degree $\le c_{\mathcal{O}} + t - 1$, so $\#(1, c_{\mathcal{O}} + t) = 0$). Since $\#(1, c_{\mathcal{O}} + t)$ is a deck invariant, $h_{\mathcal{O}}(t)$ is identical in $G$ and $H$.

   By descending induction for $k = t - 1, t - 2, \dots, 0$, dividing (1) by $t - k \ge 1$ uniquely recovers $h_{\mathcal{O}}(k)$ from the deck. Thus $h_{\mathcal{O}}^{(H)}(k) = h_{\mathcal{O}}^{(G)}(k)$ for every $\operatorname{Aut}(C_0)$-orbit $\mathcal{O}$ and every $k \ge 0$.

2. **Contiguity starting at $0$ for $t \ge 2$:**
   Suppose for contradiction that some orbit $\mathcal{O}$ and some integer $k \ge 1$ satisfy $h_{\mathcal{O}}(k) \ge 1$ and $h_{\mathcal{O}}(k - 1) = 0$. Pick $v \in \mathcal{O}(G)$ with $a_G(v) = k \ge 1$, pick $u_0 \in N_G(v) \cap M$, and form the $(m - 1)$-edge card $R := G - u_0 v$. Let $G' = R + e' \in \operatorname{supp}(f)$ be any completion of $R$ ($G' \cong G$ or $G' \cong H$).
   - In $R$, $u_0$ is the unique vertex of degree $d - 1$, $M \setminus \{u_0\}$ is the exact set of vertices of degree $d$, and every vertex of $V(C)$ has degree $\ge d + 1$.
   - Since $\delta(G') = d$, $e'$ must be incident to $u_0$: say $e' = u_0 w$ ($w \in V \setminus (\{u_0\} \cup N_R(u_0))$).
   - Cannot have $w \in M \setminus \{u_0\}$: otherwise $u_0$ rises to degree $d$ ($u_0 \in M(G')$) and $w$ rises to degree $d + 1$ ($w \in L(G')$), creating a floor edge $u_0 w$ in $G'$, contradicting $E(M(G'), L(G')) = \varnothing$.
   - Thus $w \in V(C)$. Consequently $M(G') = M$ and $C(G') = C$ as **labeled** graphs, so $\mathcal{O}(G') = \mathcal{O}(G)$ as the exact same vertex subset of $V(C)$!
   - If $w \ne v$, then vertex $v \in \mathcal{O}(G')$ retains load $a_{G'}(v) = k - 1$, giving $h_{\mathcal{O}}^{(G')}(k - 1) \ge 1 > 0 = h_{\mathcal{O}}^{(G)}(k - 1) = h_{\mathcal{O}}^{(H)}(k - 1)$, impossible!

   Hence $w = v$, so $G' = G$ is the **unique** completion of $R$ in $\operatorname{supp}(f)$, yielding $f(G) = 0$, contradiction. Thus $\{k \ge 0 : h_{\mathcal{O}}(k) > 0\} = \{0, 1, \dots, k_{\max}(\mathcal{O})\}$ for every orbit $\mathcal{O}$, proving Part 1.

3. **Proof of Corollaries 1a, 1b, 1c:**
   - **Corollary 1a ($t \ge 2 \implies \delta(C) \ge d + 1$):** Every vertex $v \in V(C)$ has $d_G(v) \ge d + 1$. By Part 1, every $\operatorname{Aut}(C)$-orbit $\mathcal{O}$ contains at least one vertex $u \in \mathcal{O}$ of load $a_G(u) = 0$, hence $d_C(\mathcal{O}) = d_C(u) = d_G(u) \ge d + 1$. Thus $\delta(C) \ge d + 1$.
   - **Corollary 1b ($L(G) = \varnothing \iff \delta(C) \ge d + 2$):** The backward direction $\delta(C) \ge d + 2 \implies L(G) = \varnothing$ (and hence $E(M, L) = \varnothing$) is trivial ($d_G(v) \ge d_C(v) \ge d + 2$ for all $v \in V(C)$). Conversely, assume $L(G) = \varnothing$ (so $E(M, L) = \varnothing$ vacuously, $C \ne \varnothing$ as above, and every $v \in V(C)$ has $d_G(v) \ge d + 2$):
     - If $t \ge 2$: by Part 1, every $\operatorname{Aut}(C)$-orbit $\mathcal{O}$ contains a vertex $u$ with $a_G(u) = 0$, so $d_C(\mathcal{O}) = d_G(u) \ge d + 2$, giving $\delta(C) \ge d + 2$.
     - If $t = 1$ (so $d = 1$ and $|M| = 1$, a single leaf $u_0$ attached to a single vertex $v_0 \in V(C)$): every $v \in V(C)$ has $d_C(v) + a_G(v) \ge 3$ with $a_G(v) \le 1$, so $d_C(v) \ge 2$ for all $v \in V(C)$. If $\delta(C) \le 2$, then $d_C(v_0) = 2$ and every $v \in V(C) \setminus \{v_0\}$ has $d_C(v) = d_G(v) \ge 3$, so $v_0$ is the **unique** vertex of degree $2$ in $C$. Because $C_H \cong C$ and $L(H) = \varnothing$, the unique leaf of $H$ must also attach to the unique degree-$2$ vertex of $C_H$, forcing $H \cong G$, contradiction! Hence $\delta(C) \ge 3 = d + 2$ when $t = 1$ as well.
   - **Corollary 1c:** If $t \ge 2$ and $h \in Z$ has $d_C(h) = d + 1$, then $a_G(h) = d_G(h) - (d + 1) \ge 1$. By Part 1, the $\operatorname{Aut}(C)$-orbit $\mathcal{O}$ of $h$ has core degree $d + 1$ and contiguous load support $\{0, 1, \dots, k_{\max}(\mathcal{O})\}$ with $k_{\max}(\mathcal{O}) \ge a_G(h) \ge 1$, so $\mathcal{O}$ contains both a vertex of load $0$ (total degree $d + 1$, in $L$) and a vertex of load $1$ (total degree $d + 2$, in $Z$). $\square$

---

### Step 2. Proof of Theorem 2 (All-$d$ Pure Bipartite Box 2A Link-Unmasking & Hypergraph `MINSTAR`)

Assume the hypotheses of Theorem 2 ($M, L, Z$ independent, $E(M, L) = \varnothing$, $d_C(h) \ge d + 2$ for all $h \in Z$). By `BOX2A_OPERATOR_CLOSURE.md` §2 and Step 4.1 (which do not assume connectedness), $C_H \cong C$, every $X \in \operatorname{supp}(f)$ lies in the pure bipartite Box 2A regime with the same $(q, s, |Z|)$ and $C(X) \cong C$, and fixing $V = M_0 \sqcup L_0 \sqcup Z_0$ with $|M_0| = q, |L_0| = s, |Z_0| = |Z|$, the factorial-normalized polynomial
$$
\Phi(a, b) = \sum_{(\alpha, \beta)} \frac{f(X_{\alpha, \beta})}{\prod_A m_\alpha(A)! \, \prod_B m_\beta(B)!} a^\alpha b^\beta
$$
satisfies $E \Phi = 0$, where $E = \sum_{|B| = d+1} \big(\sum_{h \in B} a_{B \setminus \{h\}}\big) \partial_{b_B}$. Notice also that since $C(X) \cong C$ and $L_0 = V_{d+1}(C)$, $Z_0 = V_{\ge d+2}(C)$ are intrinsically determined by $C$, the $(d + 1)$-uniform multihypergraph $\mathcal{B}(\beta)$ on $Z_0$ is isomorphic to $\mathcal{B} := \mathcal{B}(\beta_G)$ for every $(\alpha, \beta) \in \operatorname{supp}(\Phi)$!

1. **Proof of $D_R \Phi = 0$ and (H2):**
   Fix any $(d - 1)$-subset $R \subset Z_0$ (with $R = \varnothing$ when $d = 1$), and set $D_R := \sum_{z \in Z_0 \setminus R} \partial_{a_{R \cup \{z\}}}$. For any monomial $a^{\alpha'} b^\beta$ of bidegree $(q - 1, s)$, using $\frac{m_{\alpha' + \{A\}}(A)}{m_{\alpha' + \{A\}}(A)!} = \frac{1}{m_{\alpha'}(A)!}$ gives
   $$
   [a^{\alpha'} b^\beta](D_R \Phi) = \frac{1}{\prod_A m_{\alpha'}(A)! \, \prod_B m_\beta(B)!} \sum_{z \in Z_0 \setminus R} f\big(X_{\alpha' + \{R \cup \{z\}\},\; \beta}\big). \tag{2}
   $$
   If every summand in (2) is zero, then $[a^{\alpha'} b^\beta](D_R \Phi) = 0$. Otherwise, choose $z_0 \in Z_0 \setminus R$ with $X_0 := X_{\alpha' + \{R \cup \{z_0\}\}, \beta} \in \operatorname{supp}(f)$, let $m_0 \in M_0$ have neighborhood $R \cup \{z_0\}$ in $X_0$, and form the $(m - 1)$-edge labeled card $R_{\text{card}} := X_0 - m_0 z_0$. Check vertex degrees in $R_{\text{card}}$:
   - $m_0$ is the **unique** vertex of degree $d - 1$ (with $N_{R_{\text{card}}}(m_0) = R$);
   - every $u \in M_0 \setminus \{m_0\}$ has degree $d$;
   - every $x \in L_0$ has degree $d + 1$;
   - every $z \in Z_0 \setminus \{z_0\}$ has degree $d_{X_0}(z) \ge d + 2$, and $z_0$ has degree $d_{X_0}(z_0) - 1 = (d_C(z_0) + a_{X_0}(z_0)) - 1 \ge (d + 2 + 1) - 1 = d + 2$!

   Now let $X = R_{\text{card}} + e' \in \operatorname{supp}(f)$ be any completion. Since $\delta(X) = d$ and $m_0$ is the unique vertex of degree $d - 1$ in $R_{\text{card}}$, we must have $e' = m_0 w$ for some $w \in V \setminus (\{m_0\} \cup R)$. Cannot have $w \in M_0 \setminus \{m_0\}$ (else $m_0 \in M(X), w \in L(X)$ gives a floor edge $m_0 w$); cannot have $w \in L_0$ (else $w$ rises to degree $d + 2$, entering $Z(X)$, while all $d + 1 \ge 2$ neighbors of $w$ lie in $Z_0 \subseteq Z(X)$, creating safe edges in $Z(X)$!). Hence $w \in Z_0 \setminus R$, and $R_{\text{card}} + m_0 w \cong X_{\alpha' + \{R \cup \{w\}\}, \beta}$. Therefore the sum in (2) equals $\sum_{X \supset R_{\text{card}}} f(X) = 0$, proving $D_R \Phi = 0$.

   Next compute the commutator $[D_R, E]$. Because $\partial_{a_{R \cup \{z\}}}$ commutes with $\partial_{b_B}$ and $[\partial_{a_{R \cup \{z\}}}, a_{B \setminus \{h\}}] = \mathbf{1}_{B \setminus \{h\} = R \cup \{z\}}$, for each $(d + 1)$-subset $B \subseteq Z_0$ a pair $(h, z)$ with $h \in B, z \in Z_0 \setminus R$ satisfies $B \setminus \{h\} = R \cup \{z\}$ if and only if $B = R \cup \{u, v\}$ for some $\{u, v\} \subseteq Z_0 \setminus R$ ($u \ne v$), in which case there are **exact count $2$** solutions: $(h, z) = (u, v)$ and $(h, z) = (v, u)$. Thus
   $$
   [D_R, E] = 2 \sum_{\substack{\{u, v\} \subseteq Z_0 \setminus R \\ u \ne v}} \partial_{b_{R \cup \{u, v\}}} = 2 D_{\mathcal{B}, R}.
   $$
   Since $D_R \Phi = 0$ and $E \Phi = 0$, we obtain $2 D_{\mathcal{B}, R} \Phi = (D_R E - E D_R) \Phi = 0$, hence $D_{\mathcal{B}, R} \Phi = 0$. Because $D_{\mathcal{B}, R}$ acts solely on the $b$-variables, extracting the coefficient of $a^{\alpha_G}$ yields $D_{\mathcal{B}, R} F_{\mathcal{B}} = 0$, proving (H2). Moreover, extracting $[b^{\beta'}](D_{\mathcal{B}, R} F_{\mathcal{B}}) = 0$ for any multiset $\beta'$ of $s - 1$ hyperedges (multiplying by $\prod_B m_{\beta'}(B)!$) yields the exact unweighted sum identity
   $$
   \sum_{\substack{\{u, v\} \subseteq Z_0 \setminus R \\ u \ne v}} f\big(X_{\alpha_G,\; \beta' + \{R \cup \{u, v\}\}}\big) = 0. \tag{3}
   $$

2. **Proof of Part 2 (Unconditional disjointness & regular core closure):**
   Suppose for contradiction that some hyperedge $B \in \beta_G$ contains two distinct vertices $h, k \in Z_{\min}$. Set $R := B \setminus \{h, k\}$ ($|R| = d - 1$) and $\beta' := \beta_G - \{B\}$ in (3). In $\beta'$, $h$ and $k$ have hypergraph degree $r - 1$, while every other vertex of $Z_0 \setminus R$ has degree $\ge r$. For every term $\{u, v\} \subseteq Z_0 \setminus R$ in (3) giving a nonzero $f$, the completed hypergraph $\mathcal{B}(\beta' + \{R \cup \{u, v\}\})$ is isomorphic to $\mathcal{B}$, so every vertex of $Z_0$ must finish with degree $\ge r$; hence $\{u, v\}$ must raise both $h$ and $k$, forcing $\{u, v\} = \{h, k\}$. Thus $\{h, k\}$ is the unique nonzero term in (3), giving $f(G) = 0$, contradiction! If $\mathcal{B}$ is $r$-regular ($Z_{\min} = Z_0$), every hyperedge $B \in \beta_G$ has $|B| = d + 1 \ge 2$ vertices in $Z_{\min}$, immediate contradiction.

3. **Proof of Part 3 (Hypergraph Core `MINSTAR`, multiplicity shift, and local $L_{\mathcal{B}}$ bounds):**
   Let $h \in Z_{\min}$, let $B \in \beta_G$ contain $h$ (multiplicity $\mu = m_{\beta_G}(B) \ge 1$), and let $k \in B \setminus \{h\}$. By Part 2, $k \notin Z_{\min}$, so $d_{\mathcal{B}}(k) \ge r + 1$. Set $R := B \setminus \{h, k\}$ and $\beta' := \beta_G - \{B\}$ in (3). In $\beta'$, $h$ is the **unique** vertex of $Z_0 \setminus R$ having hypergraph degree $r - 1$ (since $d_{\mathcal{B}}(k) - 1 \ge r$ and every other vertex of $Z_0 \setminus R$ retains degree $\ge r$). Thus every nonzero term $\{u, v\}$ in (3) must contain $h$ to raise $h$ back to $r$, reducing (3) directly to (H1-Star):
   $$
   \sum_{w \in Z_0 \setminus (R \cup \{h\})} f\big(X_{\alpha_G,\; \beta' + \{R \cup \{h, w\}\}}\big) = 0.
   $$
   Because $w = k$ contributes $f(G) > 0$, there must exist some $w \in Z_0 \setminus B$ ($w \ne k$, $w \notin R \cup \{h\}$) such that $\mathcal{B}' := \beta' + \{B'\} \cong \mathcal{B}$ (with $B' := R \cup \{h, w\} = (B \setminus \{k\}) \cup \{w\} \ne B$) and $f(X_{\alpha_G, \mathcal{B}'}) < 0$:
   - In $\mathcal{B}'$, only $k$ changes degree ($d_{\mathcal{B}}(k) \to d_{\mathcal{B}}(k) - 1$) and $w$ changes degree ($d_{\mathcal{B}}(w) \to d_{\mathcal{B}}(w) + 1$); preservation of the degree multiset of $\mathcal{B}$ forces **$d_{\mathcal{B}}(w) = d_{\mathcal{B}}(k) - 1$**.
   - In $\mathcal{B}'$, only hyperedge $B$ changes multiplicity ($\mu \to \mu - 1$) and hyperedge $B' \ne B$ changes multiplicity ($m_{\mathcal{B}}(B') \to m_{\mathcal{B}}(B') + 1$); preservation of the hyperedge-multiplicity multiset of $\mathcal{B}$ forces **$m_{\mathcal{B}}(B') = \mu - 1$**.

   Now deduce the three immediate consequences:
   - **No parallel hyperedge ($\mu \ge 2$) incident to $Z_{\min}$ hits $L_{\mathcal{B}}$:** If $k \in L_{\mathcal{B}}$ ($d_{\mathcal{B}}(k) = r + 1$), then $d_{\mathcal{B}}(w) = r \implies w \in Z_{\min} \setminus \{h\}$. Hence $B' = R \cup \{h, w\}$ contains two distinct vertices $h, w \in Z_{\min}$, so $m_{\mathcal{B}}(B') = 0$ by Part 2, forcing $\mu - 1 = 0 \implies \mu = 1$.
   - **No $k \in L_{\mathcal{B}}$ shares hyperedges with three distinct vertices $h, u_1, u_2 \in Z_{\min}$:** Suppose $B \ni \{h, k\}$, $B_1 \ni \{u_1, k\}$, $B_2 \ni \{u_2, k\}$ ($h, u_1, u_2 \in Z_{\min}$ pairwise distinct; note $B, B_1, B_2$ are distinct because each contains at most one vertex of $Z_{\min}$ by Part 2). In any opposite completion $\mathcal{B}' = (\beta_G - \{B\}) + \{R \cup \{h, w\}\} \in \operatorname{supp}(F_{\mathcal{B}})$, we have $w \in Z_{\min} \setminus \{h\}$, $k \in Z_{\min}(\mathcal{B}')$, and $Z_{\min}(\mathcal{B}') = (Z_{\min} \setminus \{w\}) \cup \{k\}$. Both $B_1$ and $B_2$ remain present in $\mathcal{B}'$; since $u_1 \ne u_2$, at least one of $u_1, u_2$ differs from $w$ and thus lies in $Z_{\min}(\mathcal{B}')$ alongside $k$ inside $B_1$ or $B_2$, contradicting Part 2 on $\mathcal{B}'$!
   - **No twin-pair $B_1 = R \cup \{h, k\},\; B_2 = R \cup \{u, k\}$ ($h \ne u \in Z_{\min}, k \in L_{\mathcal{B}}$):** Note $m_{\mathcal{B}}(B_1) = m_{\mathcal{B}}(B_2) = 1$ (since $k \in L_{\mathcal{B}}$). Applying (H1-Star) to $(B_1, k)$ forces $w = u$ uniquely (since $B_2 \ni \{u, k\}$ remains in $\mathcal{B}'$, so $u$ must leave $Z_{\min}(\mathcal{B}')$ by Part 2!), yielding the unique opposite completion $\mathcal{B}_1 := \mathcal{B} - (R \cup \{h, k\}) + (R \cup \{h, u\})$ with $f(X_{\alpha_G, \mathcal{B}_1}) = -f(G) \ne 0$. In $\mathcal{B}_1$, $k, h \in Z_{\min}(\mathcal{B}_1)$ and $u \in L_{\mathcal{B}_1}$ form the twin-pair $R \cup \{k, u\},\; R \cup \{h, u\}$; applying (H1-Star) to $(R \cup \{k, u\}, u)$ in $\mathcal{B}_1$ uniquely forces $u \to h$, yielding $\mathcal{B}_2 := \mathcal{B}_1 - (R \cup \{k, u\}) + (R \cup \{k, h\})$ with $f(X_{\alpha_G, \mathcal{B}_2}) = +f(G)$. Applying (H1-Star) once more in $\mathcal{B}_2$ to $(R \cup \{h, u\}, h)$ ($u, k \in Z_{\min}(\mathcal{B}_2)$, $h \in L_{\mathcal{B}_2}$) uniquely forces $h \to k$, yielding
     $$
     \mathcal{B}_3 := \mathcal{B}_2 - (R \cup \{h, u\}) + (R \cup \{u, k\}) = \mathcal{B}
     $$
     with $f(X_{\alpha_G, \mathcal{B}_3}) = -f(G)$, contradicting $f(G) \ne 0$! This proves Theorem 2. $\square$

---

### Step 3. Proof of Theorem 3 ($d = 1$ Pure Bipartite Box 2A Multigraph Edge-Down Closure)

At $d = 1$, $R = \varnothing$ is the unique $(d - 1)$-subset of $Z_0$, so (H2) is verbatim (M1): $D_{\mathcal{B}} F_{\mathcal{B}} = 0$, where $D_{\mathcal{B}} = \sum_{\{u, v\} \in \binom{Z_0}{2}} \partial_{b_{\{u, v\}}}$, and every $\beta \in \operatorname{supp}(F_{\mathcal{B}})$ defines a loopless multigraph $\mathcal{B}(\beta) \cong \mathcal{B}$ on $Z_0$ with fixed leaf-load vector $\ell$ ($\alpha_G$).

1. **Proof of Part 1 (Multigraph `MINPATH_PARITY`):**
   Assume $\rho := \rho(\mathcal{B}) < \infty$ (since $M_{\mathcal{B}}$ is independent by Theorem 2.2, $\rho \ge 2$). Every $\mathcal{B}' \in \operatorname{supp}(F_{\mathcal{B}})$ is isomorphic to $\mathcal{B}$, hence satisfies $\rho(\mathcal{B}') = \rho$ and has no parallel edges between $M(\mathcal{B}')$ and $L(\mathcal{B}')$ (Theorem 2.3).
   Let $\gamma = (u_0, u_1, \dots, u_\rho)$ be any shortest $(r, r + 1)$-bridge path in $\mathcal{B}$ ($u_0, u_\rho \in M_{\mathcal{B}}$, $u_1, \dots, u_{\rho-1} \in L_{\mathcal{B}}$). We prove inductively for $k = 0, 1, \dots, \rho$ that defining $\mathcal{B}_0 := \mathcal{B}$ and $\gamma_k := (u_k, u_{k+1}, \dots, u_\rho, u_0, \dots, u_{k-1})$ (indices modulo $\rho + 1$):
   - $\mathcal{B}_k \in \operatorname{supp}(F_{\mathcal{B}})$ with $f(X_{\alpha_G, \mathcal{B}_k}) = (-1)^k f(G)$,
   - $M(\mathcal{B}_k) = (M_{\mathcal{B}} \setminus \{u_0, u_\rho\}) \cup \{u_k, u_{k-1}\}$ (for $k = 0$, this is $M_{\mathcal{B}}$; for $k \ge 1$, $\{u_k, u_{k-1}\}$ replaces $\{u_0, u_\rho\}$) and $L(\mathcal{B}_k) = (L_{\mathcal{B}} \cup \{u_0, u_\rho\}) \setminus \{u_k, u_{k-1}\}$,
   - $\gamma_k$ is a shortest $(r, r + 1)$-bridge path in $\mathcal{B}_k$ with $m_{\mathcal{B}_k}(u_k u_{k+1}) = 1$ and $m_{\mathcal{B}_k}(u_k u_{k-1}) = 0$,
   - and $\mathcal{B}_{k+1} := \mathcal{B}_k - u_k u_{k+1} + u_k u_{k-1}$ is the unique opposite completion of $\mathcal{B}_k - u_k u_{k+1}$ in (H1-Star)!

   *Inductive step at $k$:* Since $\mathcal{B}_k \in \operatorname{supp}(F_{\mathcal{B}})$ and $\gamma_k$ starts with $u_k \in M(\mathcal{B}_k)$ and $u_{k+1} \in L(\mathcal{B}_k)$, Theorem 2.3 forces $m_{\mathcal{B}_k}(u_k u_{k+1}) = 1$ (hence for $k = 0, \dots, \rho - 1$, $m_{\mathcal{B}}(u_k u_{k+1}) = 1$, because no earlier step $j < k$ touched the pair $\{u_k, u_{k+1}\}$!). Also $m_{\mathcal{B}_k}(u_k u_{k-1}) = 0$ because $u_k, u_{k-1} \in M(\mathcal{B}_k)$ and $M(\mathcal{B}_k)$ is independent. Apply (H1-Star) to $(\mathcal{B}_k,\; u_k u_{k+1},\; u_{k+1})$: any completion $\mathcal{B}' = \mathcal{B}_k - u_k u_{k+1} + u_k w \in \operatorname{supp}(F_{\mathcal{B}})$ ($w \ne u_{k+1}$) must choose $w \in M(\mathcal{B}_k) \setminus \{u_k\}$ (as $d_{\mathcal{B}_k}(w) = d_{\mathcal{B}_k}(u_{k+1}) - 1 = r$), yielding $M(\mathcal{B}') = (M(\mathcal{B}_k) \setminus \{w\}) \cup \{u_{k+1}\}$ and $L(\mathcal{B}') = (L(\mathcal{B}_k) \setminus \{u_{k+1}\}) \cup \{w\}$. The subpath $(u_{k+1}, u_{k+2}, \dots, u_{k-1})$ of $\gamma_k$ has length $\rho - 1 < \rho$, uses no edge incident to $u_k$, and has all internal vertices in $L(\mathcal{B}_k) \setminus \{u_{k+1}\} \subseteq L(\mathcal{B}')$. If $w \ne u_{k-1}$, then both $u_{k+1}$ and $u_{k-1}$ lie in $M(\mathcal{B}')$, giving an $(r, r + 1)$-bridge path of length $\rho - 1 < \rho = \rho(\mathcal{B}')$, contradiction!
   Hence $w = u_{k-1}$ is the **unique** alternative repair (which at $k = 0$ immediately rules out any fork $u_0 - u_1 - \dots - u'_\rho$ with $u'_\rho \ne u_\rho$, since $w$ would have to equal both $u_\rho$ and $u'_\rho$!). Thus (H1-Star) has only two nonzero terms, giving $f(X_{\alpha_G, \mathcal{B}_{k+1}}) = -f(X_{\alpha_G, \mathcal{B}_k}) = (-1)^{k+1} f(G)$, and advancing $M, L, \gamma$ to $k + 1$.

   After $k = \rho$, every edge in the $(\rho + 1)$-cycle $(u_0, u_1, \dots, u_\rho, u_0)$ has been deleted exactly once and added exactly once, so $\mathcal{B}_{\rho + 1} = \mathcal{B}$ as a labeled multigraph! Hence $f(G) = (-1)^{\rho + 1} f(G)$, forcing $\rho + 1$ even, i.e. $\rho \in \{3, 5, 7, \dots\}$ is odd.

2. **Proof of Part 2 (Simple-at-$M_{\mathcal{B}}$ packing & bidegreed multiplicity/order wall):**
   Assume no edge incident to $M_{\mathcal{B}}$ has multiplicity $\ge 2$ (automatic when $\mathcal{B}$ is $\{r, r + 1\}$-bidegreed by Theorem 2.3). Fix $u \in M_{\mathcal{B}}$ and split $D_{\mathcal{B}} = D_u + D_{\bar{u}}$ (commuting operators on $\mathbb{R}[\mathbf{b}]$, where $D_u = \sum_{w \ne u} \partial_{b_{\{u, w\}}}$). From $D_u F_{\mathcal{B}} = -D_{\bar{u}} F_{\mathcal{B}}$, extracting the $u$-degree $(r - 1)$ component gives $D_u F_{\mathcal{B}, u, r} = 0$ (since every monomial of $F_{\mathcal{B}}$ has $u$-degree $\ge r$ and $D_{\bar{u}}$ preserves $u$-degree). Fixing the exterior multigraph $K := \mathcal{B} - u$ and extracting the coefficient of $\prod_{e \not\ni u} b_e^{m_K(e)}$ yields the star-fiber polynomial $P_{K, r}(\mathbf{z}) = c_K \sum_{\beta_u} \frac{f(X_{\alpha_G, K + u \beta_u})}{\prod_w m_{\beta_u}(w)!} \prod_w z_w^{m_{\beta_u}(w)}$ (where $c_K := \big(\prod_{e \not\ni u} m_K(e)!\big)^{-1} > 0$ is a uniform nonzero constant) satisfying $D_{\mathbf{z}} P_{K, r}(\mathbf{z}) = 0$.
   For every nonzero monomial of $P_{K, r}(\mathbf{z})$, the completed multigraph $\mathcal{B}' = K + u \beta_u \in \operatorname{supp}(F_{\mathcal{B}})$ is isomorphic to $\mathcal{B}$ and has $u \in M(\mathcal{B}')$; hence $u$ has no incident edge of multiplicity $\ge 2$ in $\mathcal{B}'$, so $m_{\beta_u}(w) \le 1$ for all $w$, meaning $P_{K, r}(\mathbf{z})$ is **squarefree** (with $\prod_w m_{\beta_u}(w)! = 1$). Because every $\mathcal{B}' = K + uS \in \operatorname{supp}(P_{K, r})$ adds a simple star $uS$ ($|S| = r$) and has the same degree histogram as $\mathcal{B}$, setting $a'_i := |S \cap W_i(K)|$ gives $a'_{\Delta} = 0$ (where $\Delta := \Delta(\mathcal{B})$ is the maximum degree of $\mathcal{B}$, as no vertex of $K$ in $S$ can exceed degree $\Delta - 1$ without pushing $\mathcal{B}'$ past $\Delta$), so the finite telescoping sum $a'_i = \sum_{j = i + 1}^{\Delta} (n_j(\mathcal{B}) - \mathbf{1}_{j = r} - n_j(K))$ fixes $a'_i = a_i$ identically. Applying `STAR_FIBER_ERC.md` Step 4 (Boolean Hard Lefschetz at $t = 0$) to the squarefree multihomogeneous polynomial $P_{K, r}$ yields:
   - $|N_{\mathcal{B}}(u) \cap V_k(\mathcal{B})| \le |V_{k - 1}(\mathcal{B}) \setminus (N_{\mathcal{B}}(u) \cup \{u\})|$ for all $k \ge r + 1$, and $|M_{\mathcal{B}}| \ge r + 1$ whenever $\mathcal{B}$ is $\{r, r + 1\}$-bidegreed.
   - Suppose $\mathcal{B}$ is connected and $\{r, r + 1\}$-bidegreed ($V(\mathcal{B}) = M_{\mathcal{B}} \sqcup L_{\mathcal{B}}$, $B := N_{\mathcal{B}}(M_{\mathcal{B}})$, $P := L_{\mathcal{B}} \setminus B$). Since $|M_{\mathcal{B}}| \ge r + 1 \ge 4$ and $\mathcal{B}$ is connected, $\rho(\mathcal{B}) \in \{3, 5, 7, \dots\}$ is odd.
   - **Multiplicity bound on $L_{\mathcal{B}} \times L_{\mathcal{B}}$:** Let $xy$ be an edge inside $L_{\mathcal{B}}$ of multiplicity $\mu \ge 2$. Delete one copy of $xy$ in (3) ($R = \varnothing$, $\beta' = \beta_G - \{xy\}$). In $\mathcal{B} - xy$, $x$ and $y$ drop to degree $r$, so the degree-$r$ set is $M_{\mathcal{B}} \cup \{x, y\}$. Any opposite completion $e' \ne xy$ must join two distinct vertices $w_1, w_2 \in M_{\mathcal{B}} \cup \{x, y\}$ (to restore the degree histogram of $\mathcal{B}$) AND satisfy $m_{\mathcal{B} - xy}(w_1 w_2) = \mu - 1 \ge 1$ (to restore the pair-multiplicity multiset of $\mathcal{B}$). Since $M_{\mathcal{B}}$ is independent ($m = 0$) and every edge between $M_{\mathcal{B}}$ and $L_{\mathcal{B}}$ has multiplicity $\le 1$, we have $m_{\mathcal{B} - xy}(w_1 w_2) \le 1$ for every $\{w_1, w_2\} \ne \{x, y\}$ in $M_{\mathcal{B}} \cup \{x, y\}$! This immediately forces $\mu \le 2$; moreover, if both $x, y \in P = L_{\mathcal{B}} \setminus B$, then neither $x$ nor $y$ has any neighbor in $M_{\mathcal{B}}$, so $m_{\mathcal{B} - xy}(w_1 w_2) = 0$ for all $\{w_1, w_2\} \ne \{x, y\}$, forcing $\mu = 1$! Thus every edge of $\mathcal{B}$ has multiplicity $\le 2$, and $\mathcal{B}[P]$ is simple.
   - **Order lower bound when $\rho(\mathcal{B}) \ge 5$:** Every $b \in B$ has a unique neighbor in $M_{\mathcal{B}}$ (since $\rho(\mathcal{B}) \ge 3$), so $B = \bigsqcup_{u \in M_{\mathcal{B}}} B_u$ with $|B| = r |M_{\mathcal{B}}|$. For each $u \in M_{\mathcal{B}}$, since every edge incident to $u$ is simple, $d_K(b) = (r + 1) - 1 = r$ for every $b \in B_u$, so $W := W_r(K) = (M_{\mathcal{B}} \setminus \{u\}) \cup B_u$; defining $K_u := \mathcal{B} - \{ub : b \in B_u\}$ (here $K_u - u = K$) and the residual proximity graph $J_u$ on $W$ (adjacent iff $K_u - u$ contains a simple path of length $< \rho(\mathcal{B})$ with internal vertices of degree $r + 1$ in $K_u$), every $\mathcal{B}' \in \operatorname{supp}(F_{\mathcal{B}})$ satisfies $\mathcal{B}' \cong \mathcal{B}$ and hence $\rho(\mathcal{B}') = \rho(\mathcal{B}) \ge 5$. Thus `STAR_FIBER_ERC.md` Lemma B and Theorem 3 apply directly to the squarefree harmonic polynomial $P_{K_u}(\mathbf{z}_W)$ (with $D_W P_{K_u} = 0$), showing $\Delta(J_u) \le 1$ with every edge of $J_u$ joining $B_u$ to $M_{\mathcal{B}} \setminus \{u\}$. Exactly as in `STAR_FIBER_ERC.md` Corollary 4.2, $B$ is independent and every $p \in P$ is adjacent to **at most one** vertex of $B$ (two neighbors in different blocks $B_{u_1}, B_{u_2}$ give a length-$4 < 5$ bridge path; two neighbors in the same $B_u$ give a length-$2 < 5$ path in $K_u - u$ with internal vertex $p$ of degree $r + 1$ in $K_u$, giving an edge inside $B_u$ in $J_u$, violating Theorem 3). Each $b \in B$ has $r$ incidences to $P$, each of multiplicity $\le 2$ (or $= 1$ if $\mathcal{B}$ is simple), hence has at least $\lceil r / 2 \rceil$ distinct neighbors in $P$ (or $r$ if $\mathcal{B}$ is simple). Since distinct vertices of $B$ have disjoint neighborhoods in $P$, $|P| \ge \lceil r / 2 \rceil |B| = r \lceil r / 2 \rceil |M_{\mathcal{B}}|$ (or $r^2 |M_{\mathcal{B}}|$ if simple), yielding
     $$
     |Z| = |M_{\mathcal{B}}| + |B| + |P| \ge \left(1 + r + r \left\lceil \frac{r}{2} \right\rceil\right) |M_{\mathcal{B}}| \ge \left(1 + r + r \left\lceil \frac{r}{2} \right\rceil\right)(r + 1).
     $$

3. **Proof of Part 3 (Unmasked all-isomorphic completion closure):**
   For any $e = \{u, v\} \in E(\mathcal{B})$, applying (3) with $R = \varnothing$ and $\beta' = \beta_G - \{e\}$ gives $\sum_{e' \in \binom{Z_0}{2}} f(X_{\alpha_G, \beta' + \{e'\}}) = 0$. Every $e' = \{a, b\} \ne e$ contributing a nonzero term satisfies $\mathcal{B}' := \mathcal{B}(\beta' + \{e'\}) \cong \mathcal{B}$: writing $d_{\text{rem}}$ for vertex degrees in $\mathcal{B} - e$, comparing degree generating functions $\sum_{z \in Z_0} t^{d_{\mathcal{B}}(z)} = \sum_{z \in Z_0} t^{d_{\mathcal{B}'}(z)}$ yields $(t^{d_{\text{rem}}(u) + 1} - t^{d_{\text{rem}}(u)}) + (t^{d_{\text{rem}}(v) + 1} - t^{d_{\text{rem}}(v)}) = (t^{d_{\text{rem}}(a) + 1} - t^{d_{\text{rem}}(a)}) + (t^{d_{\text{rem}}(b) + 1} - t^{d_{\text{rem}}(b)})$ (valid whether $\{a, b\}$ and $\{u, v\}$ are disjoint or share an endpoint), hence $\{\!\{d_{\text{rem}}(a), d_{\text{rem}}(b)\}\!\} = \{\!\{d_{\text{rem}}(u), d_{\text{rem}}(v)\}\!\}$; likewise comparing pair-multiplicity generating functions forces $m_{\mathcal{B} - e}(e') = m_{\mathcal{B}}(e) - 1$. Since $e' = e$ contributes $f(G) > 0$, at least one $e' \ne e$ must contribute $f(X_{\alpha_G, \beta' + \{e'\}}) < 0$, i.e. $X_{\alpha_G, \beta' + \{e'\}} \cong H \not\cong G$. $\square$
