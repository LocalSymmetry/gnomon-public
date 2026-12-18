# A single leaf at a bivalent vertex

Gnomon research note · 16 December 2026 · written proof for review

## Theorem

Let $C$ be a finite connected simple graph of minimum degree two. Write $B$ for its degree-two vertices. Choose $v\in B$ with neighbors $p,q$. Write $A=d_C(p)$ and $Q=d_C(q)$. Assume

$$
A\ge5,\qquad Q\ne A-1,\qquad |N_C(p)\cap B|\ge3.
$$

Then the ordinary spanning edge deck determines the graph $G$ obtained by adjoining a single leaf at $v$. The condition on $p$ includes $v$ itself. The other neighbor $q$ can itself be bivalent. There is no degree-gap condition on the graph induced by $V(C)\setminus B$.

The working idea is to move the leaf by deleting an edge to a bivalent vertex. This alone may cycle. Deleting an edge *inside* the remaining induced graph at exactly the right place then reduces the number of possible marks.

## What the deck identifies

Call the leaf $x$ and its neighbor the mark. Suppose there are two nonisomorphic parents with the same multiset of spanning single-edge deletions. From every labeled copy of either parent and every one of its cards there must be a repair to the opposite isomorphism type. This follows by pulling the missing edge back along a card isomorphism. No common alignment of different cards is needed.

A card without isolates rules out an isolated vertex of any parent. Exactly one card has an isolate, and it has just one. Thus any rival has a unique leaf and removing that leaf gives the same unmarked core $C$ up to isomorphism. If $m$ is the number of edges, counting wedges in all cards and dividing by $m-2$ gives the parent wedge count. Its excess over the core count is the degree of the mark in the core, hence two. In particular both parents have the same degree histogram.

Call vertices of core degree at least three ordinary. The cards with a unique leaf, no isolate, and the neighbor of that leaf of degree two are exactly the cuts between the mark and an ordinary core neighbor. The original leaf edge is still present, the mark has lost an incidence, and the cut must not create a second leaf. Removing the leaf and mark in each such card gives $C-v$ rooted at the surviving neighbor. There is at least one such card. If there are two, both neighbors are ordinary and their degrees are read off at the roots by adding one. If there is only one, the other neighbor has degree $Q=2$. In that case the excess of non-induced three-edge path counts in the parent over the core is $(A-1)+(2-1)=A$, by counting paths starting at the new leaf. This count is known by averaging over the cards and dividing their sum by $m-3$. Thus in both cases the multiset of neighbor degrees is common.

We first handle $Q\ge3$. The changes for $Q=2$ are given at the end.

Write $H=C-B$ and let $L$ be the graph induced on all vertices of **parent** degree at least three. It consists of $H$ and the mark, joined to both of its core neighbors. The two mark neighbors cannot be adjacent. Otherwise cutting their common edge leaves a unique leaf, and the sum of the degrees on the marked neighbor pair must increase by two, forcing exactly that edge. Thus, even when $Q=3$, the rooted copy of $C-v$ at the chosen center $p$ gives $d_H(p)$ by counting its neighbors of degree at least three. The only other possible demotion is at $q$, which is nonadjacent to $p$.

When $A=Q$ both neighbors still have degree at least four in $C-v$. The vertices of degree at least three there therefore induce exactly $H$. The two rooted cards give the multiset of the two values $1+d_H(u)=d_L(u)$ at the mark neighbors. In particular the degree histogram of $L$ is common to both parents in this case. We will first use the common core in the case $A\ne Q$.

## Moving the leaf

At a state with mark $v$ choose any mark neighbor $p$ of degree $A$. Use both possible centers when $A=Q$. Let $p,y,s$ be a path with $y$ an unmarked bivalent vertex of the core. Its far end $s$ cannot be the mark since the mark has only ordinary core neighbors. Delete $py$. This leaves two leaves $x,y$.

If $x$ stayed the leaf, $y$ would have to receive an edge. The unchanged mark would keep its two core neighbors, one of which now has degree $A-1$, outside the allowed pair. Thus $p$ would also have to receive the edge. That is the original repair. An opposite repair must instead keep $y$ as leaf and add $xt$ with $t$ of card degree $A-1$ by the common histogram. The new mark $s$ has degree three, so it is distinct from $t$ and already had degree three. The old mark becomes ordinary and $x$ becomes bivalent in the new core.

These exterior moves preserve the labeled graph $L$ and its vertex set. The only total degrees that can change inside $L$ move between $A-1$ and $A$, both at least four. In particular a vertex in $V(L)$ of total degree three retains that total degree. The exterior consists of the leaf and unmarked bivalent vertices. If $s$ had been bivalent, it could not have become the mark. Thus a chosen center cannot have a path through two consecutive exterior bivalent vertices.

## A minimal closed collection

On all labeled copies of the two rivals on one fixed finite vertex set, draw a directed arc for each such opposite repair. Choose a sink strongly connected component which minimizes the number of distinct marks among all sink components. In a sink every allowed move stays inside, and every state in the component is reachable from every other. Denote by $S$ its set of marks and by $P$ the set of vertices that are degree-$A$ neighbors of a mark in some state of the component. A center is counted even if it has no exterior arm.

Every $s\in S$ has total degree three and $L$-degree two throughout the component. Every $b\in P$ has total degree in $\{A-1,A\}$. These sets are disjoint. Fix any state. Two facts hold.

1. Every unmarked $s\in S$ has a unique exterior neighbor $y$. The other neighbor $b$ of $y$ lies in $P$. Indeed on a path to the first marking of $s$, the path $s,y,b$ persists until the cut $by$ that marks $s$. Cutting at $s$ is impossible and $y$ cannot be the old leaf before this first change.
2. Every bivalent exterior neighbor of a center $b\in P$ leads to a mark in $S$. To see this, follow a path to a state with $b$ a chosen center. If this original arm is first cut earlier at its other end, the move would mark $b$, which is impossible. If cut at $b$, the other end is marked. In particular the other end must lie in $L$. If untouched, cut it now at $b$ and use the sink property.

Consequently exactly $|S|-1$ exterior arms occur at $P$, each leading to a different unmarked member of $S$. Here an arm is a path through a bivalent exterior vertex. The one exterior neighbor of the current mark is the leaf.

## The interior cut

If $A\ne Q$, every mark has one chosen center, whose common $L$-degree is at most $A-2$ by the hypothesis of three bivalent neighbors in the core. If $A=Q$, write $r\le R$ for the two common $L$-degrees and use the centers of degree $r$ for this count. Again $r\le A-2$. Each counted center in any state has at least $(A-1)-(A-2)=1$ exterior arm. Thus at most $|S|-1$ such centers serve $|S|$ possible marks. Some center $p$ serves two distinct marks $v,s$ in the component. Take a state in which it serves $v$. In particular $ps$ is an edge of the fixed $L$ and $s$ is unmarked.

The following argument applies whenever such sharing occurs, including sharing at an upper center in the equal-degree case. Write $z$ for the other neighbor of $s$ in $L$. By the first fact above there is an exterior arm $s,y,b$ to $b\in P$. The vertex $z$ is distinct from $v$, since $v$ and $s$ would otherwise be adjacent marks sharing $p$ and the marked neighbors would be adjacent in the state marking $v$.

Delete $ps$. The leaf remains unique, so it and its mark are fixed in every completion. The degree deficit at $p$ forces the repair to use $p$. The other endpoint of the repair must have total degree two on the card by comparison of degree histograms. Restoring $ps$ is excluded. We first show that the endpoint must be $y$.

### Excluding a different bivalent endpoint

Suppose the repair adds $pw$ with $w\ne s,y$. In the core, $s$ becomes bivalent and $w$ becomes ordinary. The former change creates exactly one edge $sy$ in the induced graph on bivalents, since $z$ is ordinary. Consequently $w$ must have had exactly one bivalent neighbor $d$ and one ordinary neighbor $a$, by invariance of the number of such edges. Neither $w$ nor $d$ can have had any neighbor in $P$ by the second arm fact. Moreover $a$ cannot be in $S$. An unmarked member of $S$ would have to lead through $w$ to a center by the first arm fact, and the mark has two ordinary core neighbors.

Put $T=S\setminus\{s\}$. In the new graph on vertices of total degree at least three, $w$ replaces $s$. Each member of $T$ has its previous two neighbors there, except possibly $z$. If $z\in T$ it has lost one neighbor and can no longer be marked. Every possible chosen center of a mark in $T$ is still in $P$. In the unequal-degree case this uses the fact that the other neighbor has degree $Q$ outside $\{A-1,A\}$, which no exterior move can change. In the equal-degree case both neighbors already belong to $P$.

Every old arm at $P$ still leads into $T$ except for the chain $b,y,s,z$, which now has two consecutive exterior bivalents. Such a chain cannot be used by an exterior move, as proved above. No arm from $P$ leads through $d$ to $w$. Each further exterior move creates only an arm to the old mark, still in $T$. Starting with $v$, induction therefore confines all subsequent marks to $T$. A reachable sink would have fewer marks, contrary to minimality.

### The only remaining repair

The opposite repair must therefore add $py$. In particular $b\ne p$, since otherwise this edge already exists. If $b=z$, exchanging $s$ and $y$ on the card identifies the repairs, again impossible.

In the new core's graph on ordinary vertices, $y$ replaces $s$. Each contributes the pair (core degree, ordinary induced degree) equal to $(3,2)$ in its respective graph. The only changes on common ordinary vertices are a loss of one induced neighbor at $z$ and a gain of one at $b$. Their core degrees are unchanged. Since both unmarked cores are isomorphic, summing induced degrees within each core-degree class forces $z$ and $b$ to have equal core degree.

If $A\ne Q$, in the state where $p$ serves $s$ the vertex $z$ has degree $Q\notin\{A-1,A\}$. That degree is constant throughout the component, whereas the degree of $b$ lies in $\{A-1,A\}$. This contradiction settles the unequal case.

## Descent when the endpoint degrees agree

Now $A=Q$ and both marked neighbors are always eligible. The interior repair need not be an exterior move. It takes us to a new labeled graph $L'$ in which $y$ replaces $s$ as a degree-two vertex. Relative to $L$, only $z$ loses a neighbor and $b$ gains one on the common vertices. The degree histogram is the same by the rooted-card argument, hence

$$
d_L(z)=d_L(b)+1.
$$

Every center in $P$ has $L$-degree $r$ or $R$. Since $p$ served $s$, the other endpoint $z$ is also a center. The displayed equation forces $R=r+1$, with $z$ upper and $b$ lower. In particular **no upper center can serve two marks**. Sharing at an upper center would require an even lower degree $r-1$ at $b$. This also disposes of $R=r$.

Return to the sharing at a lower center and perform its forced interior repair. Set $S'=(S\setminus\{s\})\cup\{y\}$. In $L'$ every neighbor of every element of $S'$ belongs to $P$. This was true for $S$ in $L$, and $y$ now has neighbors $p,b$. Every exterior arm at $P$ leads to $S'$. The only replacement is the old arm $b,y,s$ by $z,s,y$.

Starting at this repaired state, every subsequent exterior move therefore keeps the mark in $S'$. Indeed it cuts at a center in $P$, reaches the far endpoint of an arm there and creates an arm to the old mark. The graph $L'$ is fixed throughout. The new arm might start outside $P$, which does not affect this induction.

Yet $b$ previously served some mark $u\in S$ different from $s$, because $b$ was neither $p$ nor $z$. Its other center was upper, and was not $z$ by uniqueness on the upper side. In $L'$ both of $u$'s neighbors now have upper degree. Thus $u$ can never be marked. Any sink component reachable after the repair has at most $|S'|-1=|S|-1$ marks, contradicting minimality. This finishes the case $Q\ge 3$.

## One bivalent neighbor of the mark

Now let $Q=2$. We give the details that change in the argument. The other neighbor of $q$ has degree at most three. Indeed, delete $vq$. Retaining the old leaf forces $v$ to regain its degree three and $q$ to cease to be a leaf, giving the original repair. An opposite repair leaves $q$ as the new leaf. Its neighbor must have total degree three, so it cannot have started above three. This also excludes adjacency between $p$ and $q$.

The common number $|N_C(p)\cap B|$ equals the decrease from $C$ to $C-v$ in the number of edges with degree pair $(A,2)$. Only $p,q$ lose degree. The edge $vp$ disappears, $p$ falls below $A$, and the other edge at $q$ has its far end of degree at most three. Consequently every chosen center at a mark has the same $L$-degree $A-|N_C(p)\cap B|+1\le A-2$.

The same exterior moves work. For an arm $p,y,s$ the end $s$ cannot be the current mark, since that would be the forbidden incidence $pq$. Retaining the old leaf still forces the original repair, since $A-1$ is neither $A$ nor two. A move to the opposite type therefore marks $s$, already of degree three, and keeps $L$ fixed. Take a minimal sink as before.

A mark now has $L$-degree one. Every unmarked member of $S$ has two exterior links. Exactly one leads through a bivalent to a vertex of $P$. At least one is needed for its first marking. If both did, the second link would still be there just after that first marking. Its far end has degree at least $A-1\ge4$, contradicting the bound at the start of this section. Neither link can be edited earlier since the prospective mark stays of total degree three and the first such cut from a center would itself mark it. The current mark has no such link by the same bound. Every arm at $P$ again leads to a member of $S$ by the first-use argument. Thus the count is still $|S|-1$, forcing a shared center $p$ at marks $v,s$.

With $v$ marked, cut $ps$. The repair must add $pw$ for some old unmarked bivalent $w$. It cannot use $q$, since the marked-neighbor pair must retain its degree-two member. In the ordinary induced graph $H$, the departing $s$ had only one neighbor, $p$. The entering $w$ must have just one as well, by the common number of edges in $H$. Both its other neighbors are therefore bivalent in the new core. In particular $w$ cannot be the middle vertex $y$ on the arm $s,y,b$ leading to $b\in P$.

In the new high-degree graph, $w$ replaces $s$ and is attached only to $p$. No new arm from $P$ can lead to $w$. Any intervening bivalent other than $s$ would previously have been a bivalent adjacent to $w$, itself then bivalent, and to a center in $P$, contrary to the first-use property. The vertex $s$ has lost its sole high neighbor. All old arms at $P$ leading to $s$ are now blocked by successive bivalents. The members of $S\setminus\{s\}$ keep their sole neighbors in $L$, all in $P$. As before any new arm created by an exterior move leads to the previous mark. No future exterior move can escape $S\setminus\{s\}$. This gives the same contradiction to minimality and completes the proof.

## Computational checks

The accompanying program constructs 15 pairs using coupled symmetries on two cycles. Their parent orders range from 33 to 64. Each pair has identical degree and neighbor-degree signatures and isomorphic cores after deleting the respective marks. The marked parents are nonisomorphic. In each case an explicit card of the first is absent from the entire second deck. The three tested neighbor-degree pairs are $(9,6)$, $(8,8)$ and $(8,2)$. These are stress tests of the theorem’s scope. They do not exhaust its hypotheses.

## Scope

The proof concerns one attached leaf under the displayed local assumptions. It does not use arbitrary masks on unobserved coordinates. The exterior move is legal for every surviving placement, and the one interior move is taken only at a center forced to serve two marks. The unresolved general conjecture also includes lower endpoint degrees, the excluded consecutive pair, and graphs with no leaves. This argument has been checked on paper. The graph-theoretic steps have not been formalized in Lean.
