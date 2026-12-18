# An infinite bipartite obstruction

Take \(n\ge3\). There are two nonisomorphic connected simple graphs on \(N=4n+13\) vertices with \(2N-3\) edges, each obtained by attaching one leaf to the same minimum-degree-two core. The following cards agree as multisets.

* The card deleting the leaf edge.
* Both cards deleting a core edge incident to the marked vertex.
* Both cards deleting a core edge incident to the other bivalent vertex of the core. This exhausts all the cards with two leaves.

Deleting either possible marked vertex from the core produces the same graph \(K\). The graph of all restoring pairs for \(K\) consists of one four-cycle and isolated vertices. The two placements still differ, and interior cards separate them. Thus even a bipartite graph of restoring pairs, the full mixed observation and the full marked-vertex shadow do not suffice for placement.

## The construction

Use indices \(i\) modulo \(n\), \(j\) modulo four and \(a\in\{-1,1\}\). Form a graph \(H\) with vertices

\[
U_i,\quad L_i,\quad P_{i,a},\quad V_j,\quad E_j,\quad W_a .
\]

Place the \(U\)'s on an undirected cycle and the \(V\)'s in a four-clique. Add each \(U_i L_i\). Join \(P_{i,a}\) to \(U_i,L_{i+a},W_a\). Join \(E_j\) to \(V_j,V_{j+1},W_{(-1)^j}\). There are \(4n+10\) vertices and \(8n+18\) edges.

Write \([i,j]=\{U_i,V_j\}\). Add two new bivalent vertices \(y,z\) with neighborhoods \(S=[0,0]\) and \(T=[1,1]\), giving the core \(C\). Attach one leaf at \(y\) or at \(z\) to obtain the parents.

## The coupled symmetry

All vertex classes of \(H\) can be recognized without colors. The \(U\)'s have degree four. The two \(W\)'s have degree \(n+2\) and lie in no triangle. The \(V\)'s have degree five and lie in triangles. Of the degree-three vertices, \(L\)'s have no \(W\)-neighbor, \(E\)'s occur in triangles, and \(P\)'s have a \(W\)-neighbor and lie in no triangle.

The action on \(U\) is \(i\mapsto c+\alpha i\), with \(\alpha=\pm1\). The matching fixes the same action on \(L\), then the \(P\)'s force \(W_a\mapsto W_{\alpha a}\). The \(E\)'s distinguish the cycle on \(V\), allowing \(j\mapsto b+\beta j\), with \(\beta=\pm1\). The alternating signs on its edges force the relation

\[
\alpha=\beta(-1)^b .
\]

Indeed a negative \(\beta\) sends the edge starting at \(j\) to the one starting at \(b-j-1\). Every pair of actions with this sign relation extends uniquely. This group acts transitively on the pairs \([i,j]\), with a two-element stabilizer at \(S\).

For ordered pairs \(([i,j],[i+a,j+d])\) where \(a,d=\pm1\), the value \(a\,d\,(-1)^j\) is invariant. Reversing the order changes its sign. In particular no automorphism interchanges \(S,T\). The only degree-two vertices of \(C\) are \(y,z\). Removing them leaves \(H\), so the two marked parents are nonisomorphic.

## Exactly four restorations

Use \(K=C-z=H+yS\), where \(yS\) denotes the two incidences from \(y\) to \(S\). Transitivity gives \(K\simeq C-y\). Any restoring pair must avoid \(y\) because the resulting graph must have two bivalent vertices. An isomorphism to \(C\) after restoring restricts on \(H\) to an automorphism carrying the unordered pair of neighborhoods to \(\{S,T\}\). Thus every restoration arises from one of the two ordered choices with first entry fixed at \(S\). Its stabilizer acts by simultaneous negation of the two indices. The resulting four possibilities are

\[
\begin{aligned}
\mathcal U &= \{[1,1],[-1,-1]\},\\
\mathcal V &= \{[1,-1],[-1,1]\}.
\end{aligned}
\]

These form the two opposite matchings of a four-cycle. Both are single orbits of \(\operatorname{Aut}(K)\). The placement at the omitted vertex gives opposite rooted types on the two choices.

## Matching the observed cards

Deleting the leaf edge always gives \(C\) with an isolate. For each placement, deleting one of the two incidences of its marked vertex leaves \(K\) plus a path of length two attached at the surviving endpoint. Across the two choices of endpoint these rooted locations have the same multiset up to \(\operatorname{Aut}(K)\), since \(U_1,U_{-1}\) are equivalent and so are \(V_1,V_{-1}\). For deletion at the unmarked vertex, \(K\) instead retains the marked vertex. There is one leaf at the retained bivalent vertex of \(K\) and one at the surviving endpoint. The same orbit check applies since this bivalent vertex is fixed by every automorphism of \(K\). Every internal edge of \(H\) has both degrees at least three, so these are all the two-leaf cards.

The matrix description gives the same obstruction. On the four columns put \(g=(1,1,-1,-1)\), ordered as above. The incidence matrix satisfies \(Bg=0\). The only possible other root of a restoration is the retained bivalent vertex, so \(W=-e_y g^\top\) and already \(WB^\top=0\).

## Why the full decks differ

Delete an edge between two \(U\)'s. The new card still has the unique leaf and its marked neighbor, as well as exactly one bivalent vertex. The degree of the marked neighbor is unchanged. A matching card must therefore be an internal deletion as well. Strip the leaf and both special vertices to obtain \(H-e\). Its degree histogram relative to \(H\) forces a deletion between two degree-four vertices of \(H\), hence between two \(U\)'s.

Even in \(H-e\) the \(W\)'s and \(V\)'s retain the same recognizable descriptions, and the \(P,E\) are precisely the degree-three vertices having a \(W\)-neighbor. The remaining induced graph consists of the \(U\)-path with one \(L\) attached at each vertex. Its degree-one vertices are the \(L\)'s, so the path endpoints are recovered and its missing edge can be put back. A card isomorphism would now extend to the two parents, an impossibility.

## Replay

[bipartite.py](bipartite.py) constructs the graphs without vertex colors, enumerates their automorphisms and restorations, and compares the edge-deletion multisets by exact graph isomorphism. The [log](bipartite.log) gives the \(n=3\) case. Here all 42 internal cards fail to match. The proof for all \(n\) only needs the deletions between \(U\)'s.
