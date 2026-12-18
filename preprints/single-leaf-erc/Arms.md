# Repeated visits to a marked neighbor

**Extension of [Isolated.md](Isolated.md).** Use a connected simple core $C$ of minimum degree at least two, ordinary induced graph $H$ on the vertices of degree at least three, bivalent mark $v$ with two ordinary neighbors and a new leaf $x$. This time $p$ may be either neighbor of $v$, and $q$ is the other one. Put $A=\deg_C(p)$, $Q=\deg_C(q)$, and $r=1+\deg_H(p)$. Assume independence of the bivalents only when $A=3$. Suppose
$$
A\ \ge\ 2r+1,\qquad A-1\ne Q .
$$
Then the ordinary edge deck determines the graph.

Equivalently the numerical bound is $\deg_C(p)\ge 2\deg_H(p)+3$. It allows arbitrary degrees elsewhere. It includes every least-degree marked neighbor isolated in $H$.

## Locating the required endpoint

Assume rivals exist. Use the common core, the neighbor-degree multiset and the two rooted cards from [Isolated.md](Isolated.md). The case $A=3$ has $r=1$ and is already proved there. Hence $A\ge4$.

The marked neighbors cannot be adjacent. Otherwise deleting their mutual edge leaves a unique leaf at the mark, which retains its required degree three. The sum of the two marked-neighbor degrees must increase by two, forcing exactly the original edge. This argument holds on either rival.

As before the cards cutting the mark at either of its two core edges supply $C-v$ rooted at each possible surviving neighbor. A root corresponding to $p$ has degree $A-1\ge3$ there. Its degree in the subgraph on vertices of degree at least three is precisely $\deg_H(p)$, since only $q$ could have dropped out of the ordinary vertex set, and $q$ was nonadjacent to $p$. Thus both rivals admit the indicated choice of $(A,r)$.

## The invariant graph

Fix the labels of the original parent $G_0$. Let $L=G_0[V(H)\cup\{v\}]$ and $E=V(G_0)\setminus V(L)$. We alternate between labeled copies of the rivals, keeping $L$ unchanged. The current leaf $x_i$ and all unmarked bivalents are exactly $E$. The current mark $v_i$ and the ordinary vertices are exactly $V(L)$. In particular the mark has degree two in $L$. Its selected neighbor $p_i$ with the required parameters has degree $r$ in $L$ and total degree $A$.

If $p_i$ has a bivalent neighbor $y_i\in E$ with other neighbor $s_i$, cut $p_i y_i$. If the leaf $x_i$ is retained, then the mark would be unchanged and $p_i$ must be repaired because its card degree $A-1$ differs from both permitted degrees. This forces the original repair. Hence the new leaf must be $y_i$, with new mark $v_{i+1}=s_i$. The new edge joins $x_i$ to a vertex $t$ of card degree $A-1\ge3$. The new mark $s_i$ has total degree three after the repair. It cannot equal $t$ since that vertex reaches degree $A\ge4$. Therefore $s_i$ already had degree three. It is an ordinary vertex because the current mark has no bivalent neighbors.

Thus $p_i$ stays ordinary, $v_i$ becomes ordinary, $x_i$ becomes bivalent, and the next ordinary set together with the mark is again $V(L)$. Both edited edges touch $E$, preserving $L$.

## Counting unused original arms

We show that this procedure can always choose an original path $p_i,y_i,s_i$ untouched by all earlier edits, with $s_i$ a fresh mark. Start at $v_0=v,x_0=x$. Suppose all marks so far are distinct. Since each occurrence of $p_i$ as a selected vertex uses a different neighbor in $L$, this vertex has been selected at most $r-1$ times before the current selection.

Every selected vertex had original total degree at least $A-1$. Indeed, on $V(L)$ the only possible increase at any step is from card degree $A-1$ to $A$. No vertex initially below this threshold can reach degree $A$. Therefore $p_i$ has at least
$$
(A-1)-r\ \ge\ r
$$
original neighbors in $E$.

A selected vertex cannot be a past or future mark. If $r=1$, their degrees in $L$ differ. If $r\ge2$, then $A\ge5$, and every mark has total degree three, permanently below $A-1$. In particular none of these original exterior neighbors of $p_i$ is the initial leaf $x$. Each earlier chosen $y_j$ originally joined $p_j$ to the next mark $v_{j+1}$. Thus at most $r-1$ original exterior neighbors of $p_i$ were already chosen. At least one $y_i$ remains. Neither of its original edges has been edited because every edit involves a chosen exterior vertex or a previous leaf.

The transition above is now possible. The new mark $s_i$ cannot be the initial mark, whose only original exterior neighbor was $x$. At the moment any later previous mark $v_j$ became marked, its sole exterior neighbor was $y_{j-1}$. Since $y_i$ has always been adjacent to $s_i$, that excludes $s_i=v_j$ as well. This yields infinitely many distinct vertices of the finite $L$, a contradiction.

The argument supplies sufficient conditions only. In particular when an endpoint has few bivalent neighbors relative to its ordinary degree, the count need not supply an unused original path.
