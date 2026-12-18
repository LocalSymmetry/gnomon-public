# Combining both endpoint counts without independent bivalents

This is a second extension of [Isolated.md](Isolated.md), using closure under all possible new marks. Unlike [Arms.md](Arms.md), it permits adjacent bivalents elsewhere in the core.

**Theorem.** Let $C$ be a finite connected simple graph of minimum degree at least two. Write $H$ for its subgraph induced by vertices of degree at least three. Let $v$ be a degree-two vertex with both neighbors $p,q$ in $H$. For $u=p,q$ write $a_u=\deg_C(u)$ and $r_u=1+\deg_H(u)$. Declare an endpoint $u$ eligible when
$$
a_u\ge5,\qquad a_u-1\ne a_{\mathrm{other}},\qquad e_u=a_u-1-r_u>0.
$$
If
$$
\boxed{\displaystyle \sigma=\sum_{u\ \mathrm{eligible}}\frac{e_u}{r_u}\ \ge\ 1,}
$$
then attaching one new leaf $x$ at $v$ gives an ordinary edge-reconstructible graph.

For example if both neighbors have core degree six and ordinary induced degree two then each contributes $2/3$, even though neither meets the individual bound of [Arms.md](Arms.md).

## Proof

Suppose two nonisomorphic parents have the same edge deck. The common core, marked degree and unordered multiset of the two neighbor degrees follow as in [Isolated.md](Isolated.md). Both marked neighbors are ordinary in either parent, by this multiset. They are nonadjacent since cutting their mutual edge would force its restoration. The two cards with one leaf, no isolate and leaf-neighbor degree two are exactly the two cuts at the mark inside the core. Removing the leaf and its neighbor identifies the deleted core with each possible surviving endpoint as root. For an eligible endpoint this gives its $a_u$ and its $r_u$ as in [Arms.md](Arms.md), since it has degree at least four after deleting the mark and the other marked neighbor is nonadjacent to it. Hence the multiset of eligible parameter pairs is common.

Retain original labels. Let $L$ be the original parent induced on $V(H)\cup\{v\}$, and $E$ the exterior set of labels. The exterior consists of the leaf and all unmarked bivalents, and may have internal edges. We take only the following transitions, keeping $L$ and these two descriptions of the label sets fixed.

In a current labeled copy of either parent, select an eligible marked neighbor $u$ of total degree $a$. If $y$ is a current unmarked bivalent adjacent to $u$, write $s$ for its other neighbor and cut $uy$. The two leaves are the current leaf $x'$ and $y$. Retaining $x'$ would force $uy$ because the card degree $a-1$ at $u$ is neither permitted marked-neighbor degree. Thus the opposite repair retains $y$ as a leaf at $s$ and adds $x't$ with $t$ of card degree $a-1\ge4$, by degree histograms. The new mark $s$ has total degree three in the repaired parent, so it is distinct from $t$ and already had degree three. It was ordinary in the preceding state, since the previous mark cannot have a bivalent neighbor. In particular it belongs to $L$. The old mark becomes ordinary, $u$ stays ordinary, and the new leaf and bivalent exchange roles in $E$. Both edited edges touch $E$. This proves the invariants, including when $E$ has internal edges.

Let $S$ be the set of all marks reachable by any finite sequence of these transitions, including the initial one. Let $P$ be the union of all eligible neighbors across all reached states. Three facts about the **original** labels will suffice.

1. Every reached mark has original total degree three and degree two in $L$. Indeed each transition changes total degrees inside $V(L)$ only within a pair $\{a-1,a\}$ with $a\ge5$. Degree three can neither appear nor disappear there. Each reached mark therefore has just one original exterior neighbor.
2. A vertex $u\in P$ has a well-defined eligible pair $(a(u),r(u))$. Its $L$-degree $r(u)$ is fixed. Distinct eligible values of $a$ differ by at least two because a larger value consecutive to the smaller is ineligible. Thus the possible degree-change pairs are disjoint. The original total degree of $u$ was at least $a(u)-1$. Consequently its original number $c(u)$ of exterior neighbors is at least $e(u)=a(u)-1-r(u)$. In particular $P$ and $S$ are disjoint.
3. For each original incidence $uy$ with $u\in P$, $y\in E$, the original other endpoint $s$ at $y$ belongs to $S\setminus\{v\}$. Indeed $y$ is not the original leaf because $u\ne v$. Choose a sequence reaching a state with $u$ eligible. If $y$ has not yet been used in a cut, its original edges are unchanged. It cannot have served as a leaf without first being cut. Thus the cut at $uy$ is available and forces $s$ to be a reached mark. Otherwise at the first use of $y$ its two original endpoints were an eligible neighbor and the newly reached mark. Only the first can be $u$ by disjointness, so $s$ was reached then. In either case $s$ is not the initial mark, whose sole original exterior incidence is with $x$.

Part 3 gives an injection of all these original incidences into $S\setminus\{v\}$. A reached mark has just one original exterior incidence by part 1, and that exterior vertex has just one other original endpoint. Hence
$$
\sum_{u\in P} c(u)\le |S|-1 .
$$

For each $s\in S$ choose one state reaching it. The two neighbors of $s$ in $L$ are fixed. Assign weight $e(u)/r(u)$ to each eligible neighbor in this chosen state. Their sum is $\sigma$ at every $s$. Each $u\in P$ can be counted by at most its $r(u)$ neighbors in $L$, so
$$
|S|\sigma\le \sum_{u\in P} e(u)\le\sum_{u\in P} c(u)\le |S|-1 .
$$
This is incompatible with $\sigma\ge1$, proving the theorem.

The proof gives the quantitative necessary condition $\sigma\le1-1/|S|$ even when the displayed sufficient bound fails. It does not establish unconditional recovery when both marked neighbors have few incidences with bivalent vertices.
