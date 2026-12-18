# Lower-Center Exterior Dynamics and Closure of the Low Diagonal Tuple $(5, 4, 1, 1)$

**Working draft under review · LocalSymmetry / Gnomon · 17 December 2026**

Extends [CONSECUTIVE_CLOSURE.md](CONSECUTIVE_CLOSURE.md) and [TIGHT_DIAGONAL_CLOSURE.md](TIGHT_DIAGONAL_CLOSURE.md) to close the remaining low-degree consecutive-strip tuple $(A, Q, d_H(p), d_H(q)) = (5, 4, 1, 1)$ — where $d_H = 1$ admits neither triangles nor $\delta \ge 3$ subgraphs — without requiring any rooted invariant of $H$ to distinguish $p$ from $q$, and without assuming independence of $B$ or connectedness of $H$.

---

## 1. Main Theorem

Let $C$ be a finite connected simple graph of minimum degree at least two, $B = \{u \in V(C) : d_C(u) = 2\}$, and $H = C - B$. Let $v \in B$ have neighbors $p, q$ with $A = d_C(p)$ and $Q = d_C(q)$, and let $G$ be obtained from $C$ by adjoining a single leaf $x$ at $v$.

**Theorem (Closure of $(5, 4, 1, 1)$ via Lower-Center Dynamics).** *Assume*
$$
A = 5, \qquad Q = 4, \qquad d_H(p) = d_H(q) = 1.
$$
*Then the ordinary spanning edge deck determines $G$ up to isomorphism. No independence assumption on $B$, no connectedness assumption on $H$, no assumption $p' \ne q'$, and no rooted-graph distinction between $(H, p)$ and $(H, q)$ are required.*

**Remark (Higher-Degree Tight Diagonal):** The same lower-center exterior dynamics at $A \ge 6$, $Q = A - 1$, $d_H(p) = d_H(q) = A - 3$ reduces any hypothetical doubly-tied rival pair to a two-site rotating lower-center path with distinct upper centers; closing the remaining cross-sink shared-vacancy upper-arm flips for $A \ge 6$ remains open.

---

## 2. Proof

Assume for contradiction that two nonisomorphic parents $G, G^*$ have identical ordinary edge decks. Work on a fixed finite labeled vertex set $V$; every edge deletion on any labeled copy $X$ of either rival admits an *opposite repair* (adding a distinct missing edge to yield a copy of the opposite isomorphism type).

In any supported state $X$, write $x$ for the unique leaf, $v$ for its mark, $p$ for the degree-$5$ neighbor of $v$, $q$ for the degree-$4$ neighbor of $v$, $L = X[V_{\ge 3}(X)]$, and $E = V \setminus V(L)$ (the leaf plus unmarked bivalent vertices). By Step 1 of [CONSECUTIVE_CLOSURE.md](CONSECUTIVE_CLOSURE.md), both rivals share the same unlabelled core $C$, parent degree histogram, $L$-degree histogram, nonadjacency $pq \notin E(X)$, and ordered rooted types $(H, p), (H, q)$ with $r := d_L(p) = d_L(q) = 1 + d_H(p) = 2$. Here $p$ has $A - r = 3$ ordinary exterior bivalent neighbors and $q$ has $k := Q - r = 2$ ordinary exterior bivalent neighbors.

### Step 1. Lower-center exterior moves exclude flips and preserve $L$ and $V_5$

Let $y \in E \setminus \{x\}$ be an exterior bivalent neighbor of the lower center $q$ with other neighbor $s$ ($s \ne v$ since $v$ has only ordinary neighbors). Delete $qy$. The card $K = X - qy$ has exactly two leaves: $x$ (at $v$) and $y$ (at $s$), with $d_K(p) = 5$ and $d_K(q) = 3$.
- **No flip retaining $x$:** Suppose an opposite repair retains $x$ at $v$ and adds $yt$. Then $t \notin \{x, v\}$ (else $0$ leaves or $d(v) = 4$). The two core neighbors of $v$ remain $p, q$ with card degrees $\{5, 3\}$; restoring the deck-determined neighbor-degree pair $\{5, 4\}$ at $v$ forces $t = q$ (since any $t \ne q$ leaves $d(q) = 3$, giving neighbor degrees $\{5, 3\}$ or $\{6, 3\}$), restoring the original edge $qy$, impossible.
- **Forced $Q$-move:** Hence every opposite repair retains $y$ as the unique leaf at new mark $s$ and adds $xt$ with $d_K(t) = Q - 1 = 3$ (by the degree histogram). Since $d_{X'}(t) = 4 \ne 3 = d_{X'}(s)$, we have $t \ne s$ and $d_X(s) = 3$ (so $s \in V(L)$, forbidding consecutive unmarked bivalents on any lower-center arm), and $t \ne v$ ($xv \in E(K)$). Either $t = q$ (all degrees on $V(L)$ unchanged) or $q$ drops $4 \to 3$ while $t \in V(L) \setminus \{s, v\}$ rises $3 \to 4$. Both edited edges meet $E$, and every vertex of $V(L)$ keeps degree $\ge 3$, so **$L' = L$ and the degree-$5$ vertex set $V_5$ are strictly invariant under every $Q$-move**.

### Step 2. Sink components, Label Transport, and the disjoint-center contradiction

Form the finite digraph of all $Q$-moves on labeled copies of $G, G^*$ on $V$. Every state has out-degree $\ge k = 2$ and every $Q$-move flips parent isomorphism type, so every sink strongly connected component $\mathcal{S}$ contains both parent classes. By $\operatorname{Sym}(V)$-transitivity on each parent class (**Label-Transport Principle**), every supported state on $V$ belongs to a sink SCC isomorphic to $\mathcal{S}$, and all sink SCCs share the same minimum mark count $|S|$. Fix a sink SCC $\mathcal{S}$ with mark set $S$, upper-center set $P$, and lower-center set $U$. Because $L$ and $V_5$ are frozen across $\mathcal{S}$ and $S \subseteq V_3$, we have $S \cap V_5 = U \cap V_5 = \varnothing$, and every $s \in S$ has fixed $L$-neighbors $N_L(s) = \{p_s, q_s\}$ with $p_s \in V_5$ and $q_s \in U$.

**Case A ($S \cap U = \varnothing$, disjoint centers).**
1. **Fact Q1 (Inbound arms at $S$):** In every state $X \in \mathcal{S}$, every unmarked $s \in S$ has total degree $3$, $d_L(s) = 2$, and a unique exterior bivalent neighbor $y$ whose far neighbor $b$ lies in $U$. *Proof:* Under $Q$-moves, only a chosen lower center $u \in U$ can drop in degree $4 \to 3$. Since $S \cap U = \varnothing$, no vertex $s \in S$ can ever drop $4 \to 3$; because $\mathcal{S}$ is strongly connected and $d(s) = 3$ whenever $s$ is marked, every $s \in S$ maintains constant degree $3$ across all states of $\mathcal{S}$. Thus while $s$ is unmarked, its unique exterior edge $sy$ is never deleted and no other exterior edge is added at $s$; following a path in $\mathcal{S}$ to the first state marking $s$, $y$ becomes the leaf at $s$ via cutting the far edge $by$ at a chosen lower center $b \in U$.
2. **Fact Q2 (Outbound arms at $U$):** Every exterior bivalent neighbor $y$ of any $u \in U$ has its far neighbor in $S$ (follow a path in $\mathcal{S}$ to a state with lower center $u$: an earlier cut at the far end would mark $u \notin S$, impossible; cutting $uy$ marks the far end inside $S$).
3. **Lower-Center Collision Lemma ($q_s \ne q_{s'}$ for distinct $s, s' \in S$):** Suppose $q \in U$ serves two distinct marks $v, s \in S$ in $L$. Fix $X \in \mathcal{S}$ marking $v$ (with lower center $q$, upper center $p \in V_5$), and let $z = p_s \in V_5$ and exterior arm $s - y - b$ ($b \in U$) belong to $s$. Delete $qs$. The leaf $x$ stays unique (fixing $v, p, q$), $d(q)$ drops $4 \to 3$, and $d(s)$ drops $3 \to 2$; since $p$ stays at $5$, restoring $v$'s neighbor degrees $\{5, 4\}$ forces any opposite repair to add $qw$ with $w \in E \setminus \{x\}$ ($w \ne s$).
   - *Subcase $w = y$:* Here $b \ne q$ ($qy \notin E$) and $b \ne z$ ($d(b) \le 4 < 5 = d(z)$). In $L'$ ($y$ replacing $s$), $d_L(z) = r = 2$ drops to $1$ and $d_L(b) = 2$ rises to $3$, while all other $L$-degrees are unchanged, contradicting invariance of the $L$-degree histogram.
   - *Subcase $w \ne y$:* Since $C' \cong C$ preserves $|E(C[B])|$ and $s$ enters $B'$ creating one $B'$-edge $sy$, $w$ had one bivalent neighbor $d \in E \setminus \{x, y\}$ and one ordinary neighbor $a \in V(L) \setminus \{v, q, s\}$, with neither $w$ nor $d$ adjacent to $U$ and $a \notin U \cup S$ (by Facts Q1–Q2). Set $T = S \setminus \{s\}$. In $X' = X - qs + qw$, $V_5$ is unchanged, every $u' \in T$ keeps $N_{L'}(u') = \{p_{u'}, q_{u'}\}$ with $p_{u'} \in V_5$ and $q_{u'} \in U$, the arm $b - y - s$ is now blocked by adjacent bivalents $y, s$ (if $b = q$ this contradicts Step 1 immediately at $X'$), and no arm at $U$ reaches $w$. Any subsequent $Q$-move starting from $v \in T$ cuts at $U$ (marking only inside $T$) and adds $x_Y t$ at some degree-$3$ vertex $t$; even if $t \notin U$, this creates no arm at $U$ and $t$ can never become a lower center for any mark in $T$. Thus every sink SCC reachable from $X'$ has at most $|T| = |S| - 1$ marks, contradicting Label Transport.
4. **Immediate contradiction in Case A:** The Collision Lemma makes $s \mapsto q_s$ injective on $S$, so $|U| = |S|$. Yet Facts Q1–Q2 biject exterior arms at $U$ with $S \setminus \{v\}$, giving
   $$
   |S| - 1 = \sum_{u \in U} (d_X(u) - 2) \ge (|U| - 1)\cdot 1 + 2 = |U| + 1 = |S| + 1,
   $$
   impossible.

### Step 3. Paired-sink dichotomy and mandatory upper flips

Hence **Case B ($S \cap U \ne \varnothing$)** holds in every sink SCC. Pick $b \in S \cap U$; since $b$ is a mark in some state, $d_L(b) = 2$ with one neighbor in $V_5$ and one neighbor in $U$, so the unique mark $s \in S$ with lower center $q_s = b$ must also satisfy $q_b = s$. Call a state $X$ *paired* if the $L$-neighbor $q$ of its mark $v$ has $q \in S$ in the $Q$-sink of $X$. By relabeling, the paired property depends only on the parent isomorphism type. If one parent class were paired and the other unpaired, take a $Q$-move inside $\mathcal{S}$ leaving an unpaired mark $w$ (for an unpaired mark $w \in S$, we cannot have $w \in U$, since $w \in S \cap U$ would force $q_w \in S$, making $w$ paired!). Following a path in $\mathcal{S}$ to the last occasion an unpaired mark is visited before entering paired marks yields a contradiction because $q_w$ is paired and maps back into paired marks on its own $Q$-moves. Hence **every supported state in both parent classes is paired**: the mark $v$ and its lower center $q$ form a mutual pair of adjacent degree-$2$ vertices in $L$, with respective degree-$5$ neighbors $p$ and $p_q$ ($p \ne p_q$ since $v, q$ cannot share both $L$-neighbors without a multi-edge or $p = p_q$ — wait: if $p = p_q$, then $N_L(v) = \{p, q\}$ and $N_L(q) = \{p, v\}$, contradicting $pq \notin E(X)$!).

Now fix any state $X$ and consider cutting an ordinary exterior arm $py$ at the upper center $p$ ($d_X(p) = 5$, $3$ exterior arms). If no supported state admitted an opposite *upper flip* $X' = X - py + qy$ (retaining $x$ at $v$, swapping $p: 5 \to 4$ and $q: 4 \to 5$, and keeping $L' = L$), then every upper cut would force a $P$-move preserving $L$ with disjoint mark/upper-center sets $S_P \cap P = \varnothing$, giving $|S_P| - 1 \ge 2|P| + 1$ arms at $P$ against $|S_P| \le 2|P|$ (since $d_L(u) = 2$ for $u \in P$), contradiction. Because every upper flip is reversible ($X' - qy + py = X$) and $\operatorname{Sym}(V)$ acts transitively on each parent class, **every supported state admits an upper flip $X - py + qy$** (which preserves $L$, swaps degrees $5 \leftrightarrow 4$ on $p$ and $q$, and reverses the roles of $(p, q)$ at the mark $v$).

### Step 4. Reachable $L$-components are cycles and global capacity contradiction

Starting from an initial state $X_0$ (with frozen $L$), define the reachable collection $\mathscr{C}$ of connected components of $L$ that ever contain a mark under finite sequences of $Q$-moves and upper flips (both of which preserve $L$ identically!).
1. **Every $D \in \mathscr{C}$ is a cycle of length $\ge 4$:** At any state marking $v$ with mutual pair $q$ and upper center $p \in V_5$, an upper flip promotes $q$ to degree $5$ and drops $p$ to degree $4$, making $(v, p)$ the new mutual pair; a $Q$-move from $p$ (or prior $Q$-move marking $q$) advances the mark along $L$ to $p$ (or $q$) whose other $L$-neighbor $p'$ now becomes the new upper center ($d_L(p') = 2$). Walking forward without reversing traverses a cycle $D \subseteq L$ whose every vertex has $d_L = 2$ and length $|D| \ge 4$ (as $pq \notin E(L)$ forbids triangles). Because $Q$-moves preserve $V_5$ and flips only touch already-visited pairs, at $X_0$ every component $D \in \mathscr{C}$ has all vertices in $\{3, 4, 5\}$ (no vertex of $D$ can have $d_{X_0}(u) \ge 6$, since before first entry into $D$ no flip touches $D$ and $Q$-moves alter only $3 \leftrightarrow 4$, so degree $\ge 6$ would persist to first entry, contradicting $d \in \{3, 4, 5\}$ on $D$!). Specifically, at $X_0$ every $D \in \mathscr{C}$ contains $|D| - 2 \ge 2$ vertices of degree $5$ and exactly $2$ adjacent vertices of degrees $\le 4$ (the current/entry pair).
2. **Global partition:** Let $c := |\mathscr{C}| \ge 1$, $R := \bigcup_{D \in \mathscr{C}} V(D)$, $P_5 := R \cap V_5(X_0)$, and $T := R \setminus P_5$. Then $|P_5| = \sum_{D \in \mathscr{C}} (|D| - 2) \ge 2c$ and $|T| = 2c$.
3. **Every $a \in P_5$ has at least $2$ initial exterior arms in $X_0$ terminating in $R$:** Follow a shortest sequence $X_0 \to \cdots \to X_t$ of $Q$-moves and upper flips to the first state $X_t$ where $a$ is selected as the upper center of an upper flip. Before step $t$, $a$ is never the mark, never a lower center, and never an upper center, so its three incident exterior edges $a y_1, a y_2, a y_3$ are never deleted or replaced. Track the far endpoint $w_j^{(i)}$ of arm $a - y_j - w_j^{(i)}$ at step $i \le t$: the far end can change at step $i < t$ *only* if an upper flip $X_i - p_i y_j + q_i y_j$ rewires $w_j^{(i)} = p_i \in R$ to $q_i \in R$ (or a $Q$-move cuts $w_j^{(i)} y_j$, which would mark $a$, impossible before $t$). Consequently, if $w_j^{(0)} \notin R$, then inductively $w_j^{(i)} = w_j^{(0)} \notin R$ for all $i \le t$. After the upper flip at $X_t$, one arm flips away and the two remaining arms at $a$ (now lower center of degree $4$) lead to marks under subsequent $Q$-moves, hence have $w_j^{(t)} \in R$; contrapositively, **both had $w_j^{(0)} \in R$**.
4. **No initial exterior arm in $X_0$ joins two vertices $a, a' \in P_5$:** Suppose $a - y - a'$ is an initial arm with $a, a' \in P_5$. Let $X_t$ be the *first* state in a shortest reachable sequence where *either* $a$ or $a'$ is chosen as upper center (say $a$ at mark $v$ with lower center $b$). Since neither $a$ nor $a'$ was selected before $X_t$, the arm $a - y - a'$ persists unchanged to $X_t$. Move along the upper flip at $X_t$ and $Q$-move (if needed) to the state $Y$ marking $b$ with upper center $a$ ($d_Y(a) = 5$) and lower center $v$ ($d_Y(v) = 4$), still containing the arm $a - y - a'$ (with $d_Y(a') = 5$). Delete $ay$ from $Y$: retaining $y$ is impossible because $d_Y(a') = 5 > 3$ cannot become a mark; hence any opposite repair retains $x_Y$ at $b$ and adds $yt$ with $d_{Y - ay}(t) = 4$ (raising $t: 4 \to 5$ while $a$ drops $5 \to 4$). Here $t \notin \{a, b, v\}$ (if $t = v$ then mark $b$ would have two degree-$5$ neighbors $v$ and $c$, impossible; and $c \ne a$ since $b, v$'s upper centers are nonadjacent). In $Y' = Y - ay + yt$, both edited edges meet $y \notin V(L)$ and $a: 5 \to 4 \ge 3$, $t: 4 \to 5 \ge 3$, so $L' = L$ identically. Yet in $Y'$, the lower center $v$ of mark $b$ has $N_{L'}(v) = \{b, a\}$ with $d_{Y'}(b) = 3$ and $d_{Y'}(a) = 4$, contradicting that every supported state is paired (requiring $v$ to have an $L'$-neighbor in $V_5(Y')$!).
5. **Capacity contradiction:** Combining (3) and (4), every $a \in P_5$ contributes at least $2$ distinct exterior arms in $X_0$ whose far endpoints lie in $R \setminus P_5 = T$, giving at least
   $$
   2|P_5| \ge 4c
   $$
   ordinary exterior arms terminating at $T$ in $X_0$. On the other hand, every $u \in T$ has $d_L(u) = 2$ and $d_{X_0}(u) \le 4$, hence at most $2$ exterior incidences; and the initial mark $v_0 \in T$ has $0$ ordinary exterior bivalent arms (its sole exterior edge goes to the leaf $x_0$). Thus $T$ can receive at most
   $$
   2(|T| - 1) = 2(2c - 1) = 4c - 2
   $$
   ordinary exterior arms, contradicting $4c \le 4c - 2$. $\blacksquare$

---

## 3. Scope and Residual Summary

Combining [CONSECUTIVE_CLOSURE.md](CONSECUTIVE_CLOSURE.md), [TIGHT_DIAGONAL_CLOSURE.md](TIGHT_DIAGONAL_CLOSURE.md), and the Theorem above closes every local parameter tuple in the consecutive strip $A \ge 5, Q = A - 1, |N_C(p) \cap B| \ge 3$ **except**:
1. the doubly-tied tight diagonal for $A \ge 6$ ($d_H(p) = d_H(q) = A - 3$, $t_H(p) = t_H(q)$, equal $\delta \ge 3$ rooted subgraph counts, where lower-center dynamics gives a two-site rotating path reduction); and
2. the single off-diagonal tuple $(5, 4, 2, 1)$.

This proof is an independently refereed paper proof (`SOUND AFTER STATED FIXES`, with all referee fixes incorporated into Sections 2–4 above); Lean 4 formalization of the graph argument remains open.
