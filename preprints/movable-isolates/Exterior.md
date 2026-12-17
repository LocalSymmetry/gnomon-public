# 2. Moving the equations into the exterior

**Working draft.** Continue with the decorated path in [Reduction.md](Reduction.md). Put $O=V\setminus(R\cup F)$. This includes the isolates of internal degree zero and full degree $d+1$ in the first threshold set. For the first step $k,z$ may be arbitrary.

## The blank restriction

A word array is called silent here if it satisfies every occupied-letter erasure equation. A silent array which vanishes on words blank at one specified position $x$ vanishes everywhere. Erase the letter at $x$ in any other word. Every other input to that same output is blank at $x$, leaving a single possibly nonzero term. Thus any finite sum of silent arrays vanishes identically as soon as it vanishes on that blank slice. [BlankLift.lean](BlankLift.lean) formalizes these two algebraic facts. We must prove the graph conditions needed to apply them.

## Crossing the threshold

Freeze the graph on $O$ and every $R$-to-$O$ incidence. Keep the same canonical sets $R,F$, varying the $F$-to-$O$ incidences $E$. The members of $O$ which belong to $L$ can change.

Take a supported state where $x\in F$ is blank. For any edge $xu$ into $O$, the endpoint $u$ has degree at least $d+2$ since $x$ has no internal neighbor. Suppose first $\deg u=d+2$.

* The vertex $u$ cannot touch $R$. If $ur$ is an edge to $R$, choose the path order making $r$ a tip. Delete $ur$. The residual forces the minimum endpoint $r$ to be restored. A different completion must bring $u$ into $L$ while moving a former degree-$(d+1)$ vertex out. The minimum $x$ keeps its edge to $u$ and had no edge to the departing vertex. It now has exactly one internal neighbor. This is impossible, since a minimum has either zero or $k+1$ internal neighbors.
* Delete $xu$. Again $x$ must be restored, and in any different completion some degree-$(d+1)$ vertex $v$ leaves $L$ while $u$ enters. If $v$ is in $R$ or is an occupied leaf, it has a neighbor $r\in R$. That neighbor now has frozen degree $d-k$, impossible since the only frozen degrees are $d-1-k,d,d+1$. Thus $v$ was an isolate of $L$. As the threshold edge count stays fixed, $u$ enters as another isolate.

If $\deg u\ge d+3$, the other endpoint raised has residual degree at least $d+2$ and no label crosses the threshold. Consequently on the blank slice every repair stays in the $F$-to-$O$ block, with path, leaf assignment and canonical sets unchanged.

Fix a path $P$. For a residual incidence matrix $D$ with a hole in row $x$, sum the word arrays
$$
 h(Y)=\sum_{u\in O:\,xu\notin D} f(P,Y,D+xu),
$$
using zero for inputs outside this restricted support. Each is silent by the first reduction. The blank case just proved gives zero at every word blank at $x$. The blank restriction gives zero for all words. This proves the **full restricted equations on $E$** even when $x$ is occupied. For an occupied label we have proved cancellation inside the restriction, without asserting that each individual card has no completions outside it.

## Five rows at minimum degree three

From now on assume $d=3$ and $k=z=1$. Each member of $R$ has one exterior neighbor. Each member of $F$ has three. At fixed path and leaf assignment the preceding equations hold on $E$. By the sign formula the coefficients change sign under any transposition of the five rows of $E$, by jointly relabeling the parent and then restoring the leaf assignment.

Let $H$ act on $O$ by automorphisms preserving its induced graph and all neighborhoods into $R$ pointwise in the names of $R$. For any $H$-orbit $T$ of columns and $S\subseteq F$, let $a_S(T)$ count the columns of $T$ with exact neighborhood $S$ in $F$. At a supported matrix these counts depend only on $j=|S|$, say $a_j(T)$, since the independent $A_5$ action fixing $R$ is transitive on subsets of each size. The counts are the same at every supported matrix. Indeed the structures obtained by forgetting the path and leaf assignments are isomorphic. Correct any action on $R$ by the independent $S_4$ in the target. The remaining map belongs to $H$ on $O$, and its permutation of the five rows does not affect counts by size.

Cut the incidence of $x\in S$ in a column of type $S$. By the exact counts any repair in the restricted sum must add $x$ at a column in the same orbit of type $S\setminus\{x\}$. Freezing other types and applying disjoint replacement to the two types gives
$$
 a_0(T)\ge a_1(T)\ge a_2(T)\ge a_3(T)\ge a_4(T)\ge a_5(T).
$$
But $3=\sum_T(a_1+4a_2+6a_3+4a_4+a_5)$ by counting neighbors of any one row. Hence $a_2=0$ everywhere. The five sets of three neighbors are disjoint. Also an orbit with $a_1>0$ has at least six members, so none of its columns can touch $R$, whose vertices have only one exterior neighbor each.

## The four path contacts are distinct

Equality of the four contact labels is an equivalence relation invariant under the two-transitive action on $R$. If they are not distinct there is a common neighbor $u$. Write the path as $a,b,c,e$ in a supported graph $X$. Cut $au$. The minimum $a$ is forced. If $\deg u\ge6$, any alternative preserves the threshold and changes the pattern to three equal contacts and one different, impossible.

Suppose $\deg u=5$. A different completion brings $u$ into $L$ and promotes a former degree-four vertex $v$ out of it. Every retained path vertex other than $a$ now gains $u$ as an internal neighbor, so each must lose $v$ as an internal neighbor to avoid frozen degree zero. No vertex outside $R$ meets three path vertices inside $L$. Among the two middle vertices only $c$ is a nonneighbor of $a$. Thus the sole alternative is $Y=X-au+ac$ and $f(Y)=-f(X)$. Its central path is $a,b,u,e$. The retained $a,b,e$ have frozen degree one, and all other old labels in $L$ outside $R$ had frozen degree at least three and could lose at most one.

Now delete $bu$ from $X$. The residual requires raising one degree-three and one degree-four vertex. Adjacent minima $a,b$ force one of them to be raised. Raising $b$ forces raising $u$, since otherwise $u$ retains both minimum neighbors $a,e$. This restores $X$. Raising $a$ similarly forces raising $c$, since otherwise $c$ retains both minimum neighbors $b,e$. Here we use the [minimum-neighbor lemma](../invisible-tensors/Small.md) for the full signed orbit. The sole alternative is $Z=X-bu+ac$. From $Y$ to $Z$ the path $a,b,u,e$ changes to $b,a,u,e$ with all other edges fixed. Hence $f(Z)=-f(Y)=f(X)$, contradicting the restoration equation. This excludes a common neighbor.

## A word on the remaining graph

Freeze only the graph on $O$ and keep $R,F$ canonical. Delete the unique exterior edge $ru$ of a path vertex placed at a tip. The minimum $r$ must be restored. For $\deg u\ge6$ no label crosses. At degree five, $u$ enters $L$ in a different completion and some high vertex $v$ leaves. If $v$ is in $R$ or an occupied leaf, it has a neighbor in $R$. That neighbor cannot be $r$ since $rv$ must be new. It would gain frozen degree from one to two because $u$ met no other path vertex. Thus $v$ was a threshold isolate and $u$ enters as an isolate by the edge count. The equation holds for the contact of $r$. It holds for any path order since changing that order multiplies every term by the same path sign.

Each vertex of $O$ has at most one edge into $R\cup F$. A vertex with such an edge has full degree at least five. The others have degree at least four, since all minima are in $R\cup F$. Thus $O$ has minimum internal degree at least four. It also equals the 4-core of the full graph. Deleting the minima, then the two middle path vertices and remaining leaves, removes the entire complement of $O$.

Fix a path and leaf assignment. All $4!$ bijections of the four path contacts to the vertices of $R$ have the same coefficient. Relabel $R$ by a permutation, then restore the path and assignment. Each restoration contributes the sign of the permutation, so the two signs cancel. Encode the contacts by a word on $O$ with one letter $A$ of multiplicity four, five letters named by $F$ of multiplicity three each, and the remaining positions blank. These blanks are different from the one blank in the inner word on $F$.

For deletion of $A$ assign the three retained contacts to any three path vertices. The missing vertex gives the required equation with one term per possible vacant column. For a missing $F$ letter fix any bijection of the four path contacts and use the preceding incidence equations. This proves every word erasure sum. By disjoint replacement there are at least four blanks on $O$, giving $|O|\ge23$ and at least 32 vertices after removing common isolates.
