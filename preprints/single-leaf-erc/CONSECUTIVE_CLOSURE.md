# Consecutive-Degree Closure for a Single Leaf at a Bivalent Vertex

Research note · 17 December 2026 · Extends [Closure.md](Closure.md) into the consecutive endpoint-degree strip $Q = A - 1$.

## 1. Main Theorem and Classification

Let $C$ be a finite connected simple graph of minimum degree at least two. Write $B = \{u \in V(C) : d_C(u) = 2\}$ for its bivalent vertices and $H = C - B$ for the subgraph induced on its ordinary vertices (those of core degree at least three). Choose $v \in B$ with neighbors $p, q$, and set $A = d_C(p)$ and $Q = d_C(q)$.

**Theorem (Consecutive-Degree Closure).** Assume
$$
A \ge 5,\qquad Q = A - 1,\qquad |N_C(p) \cap B| \ge 3,\qquad d_H(p) \notin \{d_H(q),\, d_H(q) + 1\}.
$$
Then the ordinary spanning edge deck determines the graph $G$ obtained by adjoining a single leaf $x$ at $v$. Connectedness of $C$, independence of $B$, a degree gap in $H$, and any lower bound on $|N_C(q) \cap B|$ (beyond the mark $v$ itself) are not required.

**Corollary (Combined coverage of the consecutive strip $A \ge 5$, $Q = A - 1$, $|N_C(p) \cap B| \ge 3$).**
Combining the Theorem above with `Closure.md` applied to $q$ (when $A \ge 6$ and $|N_C(q) \cap B| \ge 3$) and `Arms.md` applied to $q$ (when $Q = 4$ and $d_H(q) = 0$) closes **every** local parameter tuple $(A, Q, d_H(p), d_H(q))$ in the strip except the exact residual set:
1. the tight diagonal $d_H(p) = d_H(q)$ with $|N_C(p) \cap B| = 3$ and $|N_C(q) \cap B| = 2$ (for $A \ge 6$), plus $(A, Q, d_H(p), d_H(q)) \in \{(5, 4, 1, 1), (5, 4, 2, 2)\}$; and
2. the single off-diagonal point $(A, Q, d_H(p), d_H(q)) = (5, 4, 2, 1)$.

In particular, whenever $d_H(p) < d_H(q)$ and $|N_C(q) \cap B| \le 2$, the criteria of `Isolated.md`, `Arms.md`, `Paired.md`, and `Closure.md` fail on both endpoints. `Gap.md` applies only under its own further conditions ($B$ independent and no two consecutive degrees in $H$, or its local version). The Theorem above needs neither.

## 2. Proof

Assume for contradiction that two nonisomorphic parents $G, G^*$ have identical multisets of spanning single-edge deletion cards. As in `Closure.md`, every edge deletion on any labeled copy of either parent must admit an *opposite repair* (adding a distinct missing edge to yield a copy of the opposite isomorphism type).

### Step 1. Deck invariants: core, non-adjacency, ordered $H$-degrees, and $L$-degree histogram

1. **Common core and mark degree.** Since $d_C(p) = A \ge 5$, $d_C(q) = A - 1 \ge 4$, and $\delta(C) \ge 2$, we have $|V(C)| \ge 6$ and $2|E(C)| \ge 5 + 4 + 4 \cdot 2 = 17$, hence $m = |E(G)| \ge 10 \ge 5$. The card $G - vp$ has no isolate (ruling out isolates in $G^*$), $G$ has no card with $\ge 2$ isolates, and exactly one card has a unique isolate (ruling out $K_2$ components and forcing a unique leaf $x^*$ at a mark $v^*$ in $G^*$, with common core $C = G - x \cong G^* - x^*$). Counting wedges over all cards and dividing by $m - 2$ gives $\text{\#wedges}(G) - \text{\#wedges}(C) = d_C(v) = 2$, and the parent degree histogram is common.
2. **Rooted cards and non-adjacency of $p, q$.** In either parent, any card with no isolate, a unique leaf, and leaf-neighbor degree $2$ must keep the unique leaf and drop the mark's degree from $3$ to $2$, so it can arise only from deleting one of the two core edges incident to the mark (at most $2$ cards). In $G$, since $A \ge 5$ and $Q = A - 1 \ge 4$, neither $vp$ nor $vq$ creates a second leaf, so there are *exact* count $2$ such cards in both parents. Removing the leaf and mark from $G - vq$ yields $C - v$ rooted at the *surviving* neighbor $p$ (degree $A - 1$ in $C - v$), and from $G - vp$ yields $C - v$ rooted at $q$ (degree $A - 2$ in $C - v$). Since $A - 1 \ne A - 2$, the unordered neighbor-degree multiset $\{A, A - 1\}$ is common and the two rooted cards are distinguished.
   - The neighbors $p, q$ cannot be adjacent: deleting $pq$ leaves $x$ as the unique leaf (since $A - 1 \ge 4, Q - 1 \ge 3$); any opposite repair cannot touch $x$ (else $0$ leaves) or $v$ (else $d(v) = 4 \ne 3$), so $v$'s neighbors remain $p, q$ with card degree sum $2A - 3$, which can increase by $2$ to $2A - 1$ only by adding $pq$ back.
3. **Exact recovery of $(d_H(p), d_H(q))$ and the degree histogram of $L$.** Since $A - 1 \ge 4$ and $Q - 1 = A - 2 \ge 3$, every vertex of $V(H)$ retains degree at least $3$ in $C - v$, while every vertex of $B \setminus \{v\}$ stays at degree $2$. Thus $\{u \in V(C - v) : d_{C-v}(u) \ge 3\} = V(H)$ identically. Counting degree-$\ge 3$ neighbors of each root recovers the **ordered** pair $(d_H(p), d_H(q))$ as a deck invariant.
   - Let $L$ be the subgraph induced on all vertices of parent degree at least $3$, namely $V(H) \cup \{v\}$. Its degree histogram is obtained from the degree histogram of $H$ (known from $C$) by inserting one degree-$2$ vertex $v$ and incrementing one copy of $d_H(p)$ and one copy of $d_H(q)$ by $1$. Hence the **degree histogram of $L$** is also a deck invariant.
   - Set $r_p = 1 + d_H(p) = d_L(p)$ and $r_q = 1 + d_H(q) = d_L(q)$. By hypothesis, $r_p \ne r_q$, $r_p \ne r_q + 1$, and $r_p = A + 1 - |N_C(p) \cap B| \le A - 2$.

### Step 2. Exterior moves preserve $L$ and exclude the $qy$ flip

In any labeled copy of either rival, let $v$ be the current mark with leaf $x$, degree-$A$ neighbor $p$, and degree-$Q$ neighbor $q$. Let $p, y, s$ be a path with $y \in B \setminus \{v\}$ an unmarked bivalent neighbor of $p$. Note $s \ne v$ (since $v$ has only ordinary neighbors in $C$). Delete $py$. The card has exactly two leaves: $x$ (at $v$) and $y$ (at $s$).

Suppose an opposite repair keeps $x$ as the leaf at $v$. An opposite repair cannot be disjoint from $\{x, y\}$ (leaving two leaves) and cannot be $xy$ (leaving zero leaves), so it must add $yt$ with $t \ne x$ (else zero leaves) and $t \ne v$ (else $d_{G'}(v) = 4 \ne 3$). Since $p$ and $q$ both have card degree $A - 1$, restoring the neighbor-degree pair $\{A, A - 1\}$ at $v$ requires $t \in \{p, q\}$. Taking $t = p$ restores the original edge, so $t = q$ (requiring $qy \notin E(G)$). In $G' = G - py + qy$:
- $p$ drops from $A$ to $A - 1 \ge 4$, $q$ rises from $A - 1$ to $A \ge 5$, and $y$ remains bivalent;
- hence $B' = B$ and $H' = H$ identically (both edited edges meet $y \in B$);
- yet in $G'$, $q$ is now the degree-$A$ neighbor of $v$ and $p$ is the degree-$Q$ neighbor, giving the ordered invariant $(d_H(q), d_H(p)) \ne (d_H(p), d_H(q))$, a contradiction.

Thus every opposite repair of $G - py$ retains $y$ as the leaf (making $s$ the new mark) and adds $xt$, where $t$ has card degree $A - 1 \ge 4$ (by the parent degree histogram). Since $t$ reaches parent degree $A \ge 5 > 3$ while the new mark $s$ has parent degree $3$, we have $s \ne t$ and $s$ already had degree $3$ (hence $s \in V(H) \subset V(L)$; in particular a chosen center cannot have a path through two consecutive unmarked bivalents). Both edited edges meet the exterior $E = (B \setminus \{v\}) \cup \{x\}$, so $V(L)$ and the labeled graph $L$ are unchanged, and total degrees inside $V(L)$ change only within $\{A - 1, A\}$ (both at least $4$, leaving every degree-$3$ vertex in $V(L)$ at degree $3$).

### Step 3. Minimal sink component and pairwise disjointness

Form the directed graph of all such exterior-move opposite repairs on labeled copies of $G, G^*$ on a fixed finite vertex set, and choose a sink strongly connected component minimizing the number $|S|$ of distinct marks appearing in it. Let:
- $S$ be the set of marks occurring in the sink;
- $P$ be the set of vertices serving as the degree-$A$ neighbor of a mark in some state of the sink;
- $Q_{\mathrm{set}}$ be the set of vertices serving as the degree-$Q$ neighbor of a mark in some state of the sink.

Since $L$ is constant across the sink:
- every $s \in S$ has $d_L(s) = 2$ and constant total degree $3$;
- every $b \in P$ has $d_L(b) = r_p \le A - 2$ and total degree in $\{A - 1, A\}$;
- every $z \in Q_{\mathrm{set}}$ has $d_L(z) = r_q \ne r_p$ and total degree in $\{A - 1, A\}$.

Because $r_p \ne r_q$ and $A - 1 \ge 4 > 3$, the sets **$S$, $P$, and $Q_{\mathrm{set}}$ are pairwise disjoint**.

The two arm facts of `Closure.md` hold verbatim:
1. **Fact 1 (Inbound arms):** In any state of the sink, every unmarked $s \in S$ has a unique exterior neighbor $y$, and the other neighbor $b$ of $y$ lies in $P$. (Follow a path to the first marking of $s$: $s$ stays at degree $3$ and $L$-degree $2$ until a cut $by$ from a chosen center $b \in P$ marks $s$.)
2. **Fact 2 (Outbound arms):** In any state of the sink, every bivalent exterior neighbor $y$ of $b \in P$ has its other neighbor in $S$. (Follow a path to a state where $b$ is a chosen center: an earlier cut at the far end would mark $b \notin S$, impossible; an earlier cut at $b$ or the available cut at that state marks the far end.)

Therefore the total number of exterior arms incident to $P$ in any state equals $|S| - 1$ (note every state has out-degree $\ge 2$ from its $\ge 2$ unmarked bivalent neighbors at $p$ and every move changes the mark, so $|S| \ge 2$). Since every $b \in P$ has total degree at least $A - 1$ and $L$-degree $r_p \le A - 2$, each $b \in P$ carries at least $(A - 1) - r_p \ge 1$ exterior arm. Summing over $P$ gives $|P| \le |S| - 1 < |S|$. Since $r_p \ne r_q$, each $s \in S$ has a unique $L$-neighbor of $L$-degree $r_p$ (its chosen center in $P$), so pigeonhole (`ConsecutiveClosure.shared_center_of_arm_budget`) forces some center $p \in P$ adjacent in $L$ to two distinct marks $v, s \in S$. In particular $r_p = d_L(p) \ge 2$, which already eliminates $d_H(p) = 0$ and ensures $d_H(p) \ge 1$ upon entering Step 4.

### Step 4. Interior cut $ps$

Choose a state $G$ in the sink with mark $v$ (neighbors $p \in P$ of degree $A$, $q \in Q_{\mathrm{set}}$ of degree $Q = A - 1$) and unmarked $s \in S \setminus \{v\}$ adjacent to $p$ in $L$. Let $z \in Q_{\mathrm{set}}$ be the other neighbor of $s$ in $L$ (clearly $z \ne v$ since $Q_{\mathrm{set}} \cap S = \emptyset$), and let $s, y, b$ ($b \in P$) be the unique exterior arm of $s$ given by Fact 1.

Delete $ps$. Since $d(p) = A \ge 5$ and $d(s) = 3$, the leaf $x$ remains unique and fixes the mark $v$. On $G - ps$, both $p$ and $q$ have degree $A - 1$, and $s$ has degree $2$. Comparing degree histograms shows that any opposite repair joins a vertex $u \in \{p, q\}$ (raising it from $A - 1$ to $A$) to a vertex $w$ of card degree $2$ (raising it from $2$ to $3$).

#### Case 4a. Excluding any cross-endpoint repair $qw$

Suppose the repair adds $qw$, yielding $G' = G - ps + qw$. In $G'$, $q$ becomes the degree-$A$ neighbor of $v$ and $p$ becomes the degree-$Q$ neighbor of $v$.
- If $w = s$ (so $qs \notin E(G)$), then $B' = B$ and $V(H') = V(H)$, giving $d_{H'}(p) = d_H(p) - 1$ and $d_{H'}(q) = d_H(q) + 1$.
- If $w \ne s$ (so $w \in B \setminus \{v\}$), then $V(H') = (V(H) \setminus \{s\}) \cup \{w\}$, giving
  $$
  d_{H'}(p) = d_H(p) - 1 + \mathbf{1}_{pw \in E(G)},\qquad
  d_{H'}(q) = d_H(q) + 1 - \mathbf{1}_{qs \in E(G)}.
  $$
In both subcases, the deck invariant $(d_{H'}(q), d_{H'}(p)) = (d_H(p), d_H(q))$ together with $d_H(p) \ne d_H(q)$ forces $d_H(p) = d_H(q) + 1$ (`ConsecutiveClosure.qw_repair_impossible`), contradicting our hypothesis. Thus every opposite repair of $G - ps$ has the form $pw$ with $w \in B \setminus \{v\}$.

#### Case 4b. Excluding $pw$ with $w \ne y$

Since $pw \notin E(G)$, $w \ne y$, $N_G(s) = \{p, z, y\}$, $N_G(y) = \{s, b\}$, and $N_C(v) = \{p, q\}$, the vertex $w$ is nonadjacent in $C$ to $p, v, s, y$. In the new core $C' = (G - ps + pw) - x$, $s$ enters $B'$ (creating exactly one edge $sy$ inside $B'$, since $z$ is ordinary) and $w$ leaves $B'$ (so $w$ must have had exactly one bivalent neighbor $d \in B \setminus \{v, y\}$ and one ordinary neighbor $a \in V(H) \setminus \{p, s\}$, preserving $|E(C[B])|$). By Fact 2, neither $w$ nor $d$ has a neighbor in $P$ (so $a \notin P$), and by Fact 1, $a \notin S$ (and $d$ has no neighbor in $S$).

In the new high-degree graph $L'$ (where $w$ replaces $s$, adjacent to $p$ and $a$), $N_{L'}(w) = \{p, a\}$ is disjoint from $S$, so every $u \in T = S \setminus \{s\}$ retains its exact two $L$-neighbors $p_u \in P$ and $q_u \in Q_{\mathrm{set}}$ in $L'$. Split on whether $a = z$:
- **If $a = z$:** then $z$ loses $s$ and gains $w$, so $d_{L'}(u') = d_L(u')$ for every $u' \in V(L) \setminus \{s\}$. Every $u \in T$ retains $d_{L'}(p_u) = r_p$ and $d_{L'}(q_u) = r_q \ne r_p$, so $p_u \in P$ is its unique neighbor of $L'$-degree $r_p$. (Although $w$ has $L'$-neighbors $p, z$ of degrees $r_p, r_q$, its sole exterior neighbor $d$ has no neighbor in $P$, so no arm from $P$ leads to $w$.)
- **If $a \ne z$:** then the only $L$-degree changes on $V(L) \setminus \{s\}$ are $d_{L'}(z) = r_q - 1$ and $d_{L'}(a) = d_L(a) + 1$ (hence $q \notin \{z, a\}$ since $G'$ is a valid rival with $d_{L'}(q) = r_q$). For every $u \in T$, $d_{L'}(p_u) = r_p$ (as $a, z \notin P$); if $q_u \notin \{z, a\}$, then $d_{L'}(q_u) = r_q \ne r_p$, so $p_u \in P$ is its unique neighbor of $L'$-degree $r_p$; if $q_u \in \{z, a\}$, then $d_{L'}(q_u) \in \{r_q - 1, r_q + 1\} \not\ni r_q$, so $\{d_{L'}(p_u), d_{L'}(q_u)\} \ne \{r_p, r_q\}$ and $u$ can never be marked.

Thus in both subcases every markable vertex in $T$ has its chosen center in $P$. In $G'$, $N_{G'}(s) = \{z, y\}$ has no neighbor in $P$, so every exterior arm at $P$ still leads into $T$ except the single blocked arm $b, y, s$ (which now has two consecutive exterior bivalents $y, s$; since $z \notin P$ is never a chosen center for $T$ and no added $x_i t_i$ touches $s \in E' = (B' \setminus \{v\}) \cup \{x\}$, $s$ stays bivalent adjacent to $y, z$, and reaching a state where $b$ is a chosen center would contradict Step 2 immediately on cutting $by$). Starting from $v \in T$, induction shows every future exterior move on $G'$ keeps the mark in $T$ and adds new arms at $P$ only pointing to old marks in $T$. Because every reached state lies in the same global exterior-move digraph on the fixed vertex set $V$ and has out-degree $\ge 2$, any sink component reachable from $G'$ has at most $|T| = |S| - 1$ marks, contradicting minimality.

#### Case 4c. The remaining repair $py$ ($w = y$)

Hence the repair must add $py$. In particular $b \ne p$ (otherwise $py \in E(G)$), and $b \ne z$ (since $P \cap Q_{\mathrm{set}} = \emptyset$). In $L'$, $y$ replaces $s$ (both have $L$-degree $2$), $p$ retains $L'$-degree $r_p$, $z$ drops from $r_q$ to $r_q - 1$, and $b$ rises from $r_p$ to $r_p + 1$, with all other $L$-degrees unchanged. By invariance of the $L$-degree histogram (`ConsecutiveClosure.py_interior_forces_rq_eq_rp_add_one`),
$$
\{r_q, r_p\} = \{r_q - 1, r_p + 1\} \implies r_q = r_p + 1.
$$
If $r_q \ne r_p + 1$, we have an immediate contradiction.

### Step 5. Descent when $r_q = r_p + 1$

Assume now $r_q = r_p + 1$ (i.e. $d_H(q) = d_H(p) + 1$).

**Claim (Unique upper neighbor).** *No vertex $z \in Q_{\mathrm{set}}$ is adjacent in $L$ to two distinct marks $s, u \in S$.*

*Proof of Claim.* Suppose $z \in Q_{\mathrm{set}}$ serves two distinct marks $s, u \in S$. Choose a state $G_u$ in the sink where $u$ is marked, with degree-$A$ neighbor $b_u \in P$ ($L$-degree $r_p$) and degree-$Q$ neighbor $z \in Q_{\mathrm{set}}$ ($L$-degree $r_q = r_p + 1$). Let $p_s \in P$ be the other $L$-neighbor of the unmarked $s \in S \setminus \{u\}$, and let $s, y_s, b_s$ ($b_s \in P$) be the exterior arm of $s$ from Fact 1.

Delete $zs$ from $G_u$. The leaf at $u$ remains unique, fixing the mark $u$. Because $z$ drops from $Q = A - 1$ to $Q - 1 = A - 2 \notin \{A, A - 1\}$, **every** opposite repair of $G_u - zs$ must touch $z$, and by the degree histogram must join $z$ to a vertex $w$ of card degree $2$ ($w \ne s$; this holds also when $A = 5$, where $d_{G_u - zs}(z) = A - 2 = 3$ and $z$ rises from $3$ to $4$ while $w$ rises from $2$ to $3$).
- If $w = y_s$: note $z y_s \notin E(G_u)$ since $b_s \in P$ and $z \notin P$. If $b_s = p_s$, then on the card $G_u - zs$, $s$ and $y_s$ are adjacent degree-$2$ vertices both adjacent only to $p_s$; transposing $s$ and $y_s$ is a card automorphism carrying $zs$ to $z y_s$, impossible for an opposite repair. If $b_s \ne p_s$, then in $L'$ ($y_s$ replacing $s$), $p_s$ drops from $r_p$ to $r_p - 1$ and $b_s$ rises from $r_p$ to $r_p + 1$ while all other $L$-degrees are unchanged, contradicting invariance of the $L$-degree histogram (`ConsecutiveClosure.zs_zy_interior_impossible`).
- If $w \ne y_s$: just as in Case 4b, $s$ enters $B'$ creating one edge $s y_s$ in $B'$, so $w$ had one bivalent neighbor $d$ and one ordinary neighbor $a$, with $a \notin P \cup S$ (and $a \ne z$ since $zw \notin E(G_u)$). Crucially, $a \ne p_s$ holds automatically because $p_s \in P$ and $a \notin P$ (so no degree cancellation occurs here). In $L'$ ($w$ replacing $s$, with $N_{L'}(w) = \{z, a\}$ disjoint from $S$), the exact $L$-degree changes on $V(L) \setminus \{s\}$ are $d_{L'}(p_s) = r_p - 1$ and $d_{L'}(a) = d_L(a) + 1$. Since $G'_u$ is a valid rival with $u$ marked, $b_u \ne p_s$ (as $d_{L'}(b_u) = r_p$). Every $w' \in T = S \setminus \{s\}$ retains $N_{L'}(w') = \{p_{w'}, q_{w'}\}$: if $p_{w'} = p_s$ then $d_{L'}(p_{w'}) = r_p - 1 \notin \{r_p, r_q\}$; if $q_{w'} = a$ then $d_{L'}(q_{w'}) = r_q + 1 = r_p + 2 \notin \{r_p, r_q\}$; in all remaining cases $p_{w'} \in P \setminus \{p_s\}$ is the unique neighbor of $L'$-degree $r_p$. In $G'_u$, $N_{G'_u}(s) = \{p_s, y_s\}$ has no neighbor in $P \setminus \{p_s\}$, and $p_s$ (now $L'$-degree $r_p - 1$) can never be a chosen center for $T$, so every exterior arm at $P \setminus \{p_s\}$ leads into $T$ except possibly the persistent blocked arm $b_s, y_s, s$. Starting from $u \in T$, every reachable sink component lies inside $T$, contradicting minimality of $|S|$. $\square$

Now return to the repaired state $G' = G - ps + py$ of Case 4c, and put $S' = (S \setminus \{s\}) \cup \{y\}$. In $L'$:
- $y$ has neighbors $p$ ($L'$-degree $r_p$) and $b$ ($L'$-degree $r_p + 1 = r_q$), so its unique neighbor of $L'$-degree $r_p$ is $p \in P \setminus \{b\}$;
- every $w' \in S \setminus \{s\}$ retains $N_{L'}(w') = \{p_{w'}, q_{w'}\}$ (as $N_{G'}(y) = \{p, b, s\}$ is disjoint from $S \setminus \{s\}$), and has $q_{w'} \ne z$ by the Unique Upper Neighbor Claim (since $z$ already served $s$), hence $d_{L'}(q_{w'}) = r_q$;
- note explicitly that although $d_{L'}(z) = r_q - 1 = r_p$ and $z - s - y$ is an exterior arm to $y$, **$z$ has zero neighbors in $S'$ in $L'$** (since $N_{L'}(y) = \{p, b\} \subset P \not\ni z$ and $q_{w'} \ne z$ for every $w' \in S \setminus \{s\}$), so $z$ can never become a chosen center while marks remain in $S'$;
- if $p_{w'} \ne b$, then $d_{L'}(p_{w'}) = r_p$, so $w'$'s unique neighbor of $L'$-degree $r_p$ lies in $P \setminus \{b\}$;
- if $p_{w'} = b$, then **both** neighbors of $w'$ ($b$ and $q_{w'}$) have $L'$-degree $r_q$, so $w'$ can **never** be marked in any exterior move from $G'$.

Since $b \in P$, $b$ served some mark $u \in S$ in the sink; as $b \notin \{p, z\}$, we have $u \in S \setminus \{s\}$ and $u \ne v$ (since $p_v = p \ne b$). Thus $u \in S'$ can never be marked. In $G'$, $N_{G'}(s) = \{z, y\}$ has no neighbor in $P \setminus \{b\}$, so every exterior arm at $P \setminus \{b\}$ in $G'$ is unchanged from $G$ (Fact 1 gave $s$ only the single arm to $b$) and therefore leads into $S \setminus \{s\} \subset S'$. Starting from $v \in S' \setminus \{u\}$, every legal exterior move cuts at a center in $P \setminus \{b\}$, either hitting an immediate contradiction if it attempts to mark $u$, or staying strictly inside $S' \setminus \{u\}$ of size $|S| - 1$ (attaching the old leaf to $b$ or $z$ creates no arm at $P \setminus \{b\}$ and never allows $b$ or $z$ to serve as a chosen center). Any reachable sink component therefore has at most $|S| - 1$ marks, contradicting minimality. This completes the proof. $\blacksquare$

## 3. Verification and Scope

1. **Adversarial stress tests (`stress_consecutive.py`, `stress_consecutive.log`, `stress_consecutive_results.json`):** 25 nonisomorphic coupled-cycle pairs across 5 parameter families (`|V| = 49..112`, `|E| = 81..206`), including `(A, Q) = (8, 7)` with `d_H = (5, 6)`, `(9, 8)` with `d_H = (5, 7)`, `(5, 4)` with `d_H = (2, 3)` and `(1, 3)`, and `(9, 8)` with `biv = (4, 2)` — all with adjacent bivalents (`B` non-independent), all strictly outside `Closure.md`, `Gap.md`, `Isolated.md`, `Arms.md`, and `Paired.md` on both endpoints. All `25/25` match the deck-extracted invariants and split explicitly on the ordinary edge deck (`EXIT=0`).
2. **Pure-kernel Lean 4.36.0 audit (`ConsecutiveClosureAudit.lean`, `lean_audit.log`):** Compiles with `EXIT=0`, 0 errors, 0 warnings, 0 `sorry`, 0 Mathlib. Machine-checks the two-point histogram equivalence, exclusion of `qw` and `zs + z y_s`, finite pigeonhole + arm-budget center sharing, the complete classification of the strip $A \ge 5, Q = A - 1, |N_C(p) \cap B| \ge 3$, and the strict-extension theorem over `Closure.md` and `Arms.md`.
3. **Scope boundary:** The graph-theoretic steps (Step 1–5) are paper arguments tested on 25 adversarial instances; only the finite arithmetic, histogram, pigeonhole, and parameter-classification lemmas are formalized in Lean. General ERC (including the remaining diagonal residual $d_H(p) = d_H(q)$, the single point $(5, 4, 2, 1)$, lower degrees $A \le 4$, fewer than 3 bivalent neighbors, and leafless graphs) remains open.
