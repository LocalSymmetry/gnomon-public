# A bivalent mark with an isolated neighbor

Private mathematical proof for review, 16 December 2026. This removes a degree gap from the isolated-neighbor case of [Gap.md](../2026-12-16_gnomon-lts-pendant/Gap.md).

**Theorem.** Let $C$ be a connected simple graph of minimum degree at least two. Suppose the vertices $B$ of degree two form an independent set. Put $H=C-B$. Add one new leaf $x$ at $v\in B$. Let $p,q$ be the two neighbors of $v$ and suppose
$$
A=\deg_C(p)\ \le\ Q=\deg_C(q), \qquad \deg_H(p)=0 .
$$
Then the resulting graph is determined by its ordinary spanning edge deck. No restriction on the other degrees of $H$ is needed.

## What every rival must preserve

Suppose two nonisomorphic rivals have equal decks. Some card has no isolate. Just one card has an isolate, and that card has only one. Thus both rivals have no isolate and have a unique leaf, and dropping the isolate in that card identifies their common core $C$. The difference in incident edge-pair counts between parent and core gives the core degree of the mark. As in [Shadow.md](../2026-12-16_gnomon-lts-pendant/Shadow.md), the ordinary edge deck gives the vertex deck by counting smaller subgraphs and descending from noninduced to induced counts. The only vertex deletion creating an isolate deletes the mark. Its remaining graph gives $K=C-v$, after dropping that isolate. In particular the multiset $\{A,Q\}$ is known by comparing degree tails in $C$ and $K$, accounting for the removed vertex $v$. The number of four-cycles through the mark is also known, by subtracting the number in $K$ from that in $C$.

In either rival and after any relabeling, each edge cut must admit an opposite repair, meaning an added edge giving a copy of the other rival. A repair giving a copy of the same rival cannot serve this purpose.

For a bivalent neighbor $y\ne v$ of $p$ let $s$ be its other neighbor. Cut $py$. The two leaves are $x,y$ at $v,s$. If $x$ is retained, the opposite completion would have to add an edge at $y$. The mark $v$ is already of parent degree three. Its two core neighbors are unchanged and $p$ has dropped below their minimum allowed degree. Thus only $py$ could restore the degrees, impossible. Consequently the other completion retains $y$ at $s$ and adds an edge $xt$. In particular $s$ already has degree three, as the new mark, and $t$ has degree $A-1$ on the card by the two restored degree increments. Equivalently, the two possible restorations both use a leaf and their other endpoints must have equal card degrees.

## The case A = 3

The three neighbors of $p$ are $v,y,z$, all bivalent. If all three lead to $q$, the preceding cut implies $\deg_C(q)=3$, and connectedness gives $C=K_{2,3}$ with equivalent bivalent vertices. We may therefore choose $y$ with $s\ne q$.

The opposite repair $xt$ cannot use $t=p$. It would create a triangle $xvp$, whereas the removed edge $py$ lay on no triangle because $p$ has only bivalent neighbors. Triangle counts in both parents agree since both have core $C$. Hence $p$ becomes bivalent. Its still adjacent bivalent neighbor $z$ must be promoted by the repair, so $t=z$.

This creates the four-cycle $p,v,x,z,p$. Since both parents have the same number of four-cycles, the removed $py$ must also have belonged to one. The only candidates for the common neighbor of $p,s$ other than $y$ are $v,z$. Since $s\ne q$, only $z$ is possible. Thus $z$ also leads to $s$.

Now return to the original parent and cut $sy$. The leaves are $x,y$ at $v,p$. If $x$ is retained, $s$ must either be restored by the original edge or stay bivalent. In the latter case independence forces $z$ to be promoted by $yz$, creating a triangle $pyz$ when none through $sy$ was removed. If $y$ is retained, the new mark $p$ is bivalent in the new core, so $z$ must again be promoted, this time by $xz$. The new mark $p$ now lies on $p,v,x,z,p$. The old mark $v$ lay on no four-cycle, since the only other neighbors of $p$ were $y,z$, both leading to $s\ne q$. This contradicts the common number of four-cycles through the mark.

## The case A ≥ 4

First we verify that every copy of either parent admits a choice of $p$ as in the theorem. Since $A,Q\ge4$, deleting $v$ in the core leaves its neighbors of degree at least three. The subgraph induced by vertices of degree at least three in $K$ is precisely $H$. To see the association between the two degrees and the two induced degrees, use the two cards deleting $vp,vq$. They are exactly the cards with one leaf, no isolate and that leaf's neighbor of degree two. Removing the leaf and its neighbor gives $K$ with the surviving endpoint identified. Thus the multiset of pairs
$$
\{(\deg_C(p),\deg_H(p)),\,(\deg_C(q),\deg_H(q))\}
$$
is known, since the surviving endpoint has degree in $K$ one below its original core degree. In particular a minimum-degree endpoint isolated in the current $H$ can always be chosen.

Fix the original labels. Let $L$ be the graph induced in the original parent by $V(H)\cup\{v\}$. The exterior set of labels is $E=(B\setminus\{v\})\cup\{x\}$. Initially all vertices in $E$ are leaves or bivalent with all their neighbors in $L$.

We inductively alternate between the two rival types. At step $i$ let the current mark and leaf be $v_i,x_i$, starting with $v_0=v,x_0=x$. We maintain that the graph on $V(L)$ is unchanged, that its vertices are exactly the current ordinary core vertices together with $v_i$, and that $E$ consists of the current leaf and all unmarked bivalent vertices. Under these conditions each vertex of $E$ has all its neighbors in $L$ by independence in the current core.

The current mark has degree two in $L$. Its chosen neighbor $p_i$ has degree one in $L$ because it is isolated among the ordinary vertices. Each new mark therefore gives a new $p_i$, since the latter has just one neighbor in the fixed graph $L$.

Suppose the marks so far are distinct. The vertex $p_i$ has at least two original neighbors in $E$, by its original core degree at least three and its degree one in $L$. None of these neighbors is the original leaf $x$. Choose any such neighbor $y_i$ and write $s_i$ for its other original neighbor. The earlier vertices $y_j$ used for cuts, $j<i$, each originally joined a degree-one vertex $p_j$ of $L$ to a degree-two vertex $v_{j+1}$ of $L$. Thus none could have been incident to the new degree-one vertex $p_i$. In particular $y_i$ has never been chosen. All edits so far involved a chosen $y_j$ or the leaf at the time, which was $x$ or a previously chosen $y_j$. Hence the path $p_i,y_i,s_i$ is still unchanged.

Cut $p_i y_i$. By the forced orientation above the opposite repair retains $y_i$ as leaf at $s_i$ and adds $x_i t$. The endpoint $t$ has card degree $A-1\ge3$, so it is an ordinary vertex, and $p_i$ also stays ordinary. The old mark becomes ordinary, the new mark $s_i$ was ordinary and becomes bivalent in the new core, and the old leaf becomes bivalent. This proves the invariant for the next step. In particular $v_{i+1}=s_i$ has degree two in the unchanged $L$ and just one exterior neighbor, $y_i$, on the new parent.

Finally $s_i$ is a fresh mark. It cannot be $v_0$, whose only original exterior neighbor was $x$. For $1\le j\le i$, at the moment $v_j$ was first marked its only exterior neighbor was $y_{j-1}$. The untouched $y_i$ has been adjacent to $s_i$ throughout, so $s_i$ cannot be any of those $v_j$. This completes the induction and would give infinitely many distinct marks in the finite $L$. The contradiction proves the theorem.

The proof uses a new card on the current labeled parent at each step. It needs no simultaneous alignment of the original deck and no common choice of repairs.
