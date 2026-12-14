# Three vertex-deletion types for a tree

**LocalSymmetry / Gnomon · 13 December 2026 · AI-assisted preprint, v1.1**

**Proof candidate for review.** Sections 1–5 give the written argument for the universal bound. [Statement.lean](Statement.lean) defines the claim as a proposition. The [verification guide](README.md) separates the results proved in Lean from the remaining steps.

## The statement

Write $S(T)=\{[T-v]:v\in V(T)\}$, a **set** of unlabelled forest types. Retain isolated vertices. A witness is a subset $D\subseteq S(T)$ chosen using $T$. The rival is told only these types. It can use a different isomorphism for each card, and repeated requests for one type require only one occurrence.

**Proposed theorem.** For each tree $T$ of order $n\ge3$ there is a witness of at most **three** types such that every tree $G$ with $D\subseteq S(G)$ is isomorphic to $T$, with exactly one possible ordered exception. The exception has $T$ the six-vertex double star with two leaves at each end of its central edge and $G$ the spider with arms $1,1,3$.

The exception is real. The only two types for the double star are a five-vertex fork and a path on three vertices with two isolates. In the spider, remove the far leaf or the branch vertex respectively. The degree-square sums are 22 and 20. Adding equality of this one scalar therefore gives the implication for **every** tree. For orders other than six no scalar is used.

Among trees admitting an identifying witness without the scalar, three types can be necessary. See Section 6. No assertion about priority is intended. In the usual reconstruction-number problem, matching two copies of a repeated type can require two different vertices of the rival. Here there is no such requirement. For background see [Welhan, *Reconstructing trees from two cards*](https://doi.org/10.1002/jgt.20424), [Manvel, *Reconstruction of trees*](https://doi.org/10.4153/CJM-1970-007-4) and the discussion of removal-similarity in [Asciak, Lauri, Myrvold and Pannone, Theorem 2.1](https://ajc.maths.uq.edu.au/pdf/60/ajc_v60_p169.pdf).

## 1. Four elementary tools

Write $|A|$ for the number of vertices of a rooted tree $A$, $U(A)$ for its unrooted type, $F(A)$ for the multiset of unrooted components left by deleting its root and $P A$ for the rooted tree obtained by adding a new root with only child $A$. Write $P^i$ for iteration. A child always means a whole child subtree when specifying a size. A rooted leaf trim removes a leaf other than the root. Comparisons of rooted trees preserve the root.

**1. Path extension.** If $U(P^i A)=U(P^i B)$ and $U(P^j A)=U(P^j B)$ for $0\le i<j$, then $A=B$ as rooted types.

It suffices to treat $i=0$ by replacing both trees by their $i$-fold extensions and eventually stripping the common stems. Fix $b=j-i>0$. We prove by induction on order that attaching a path of $b$ new vertices at either of two vertices of a tree $W$ produces isomorphic trees only if an automorphism of $W$ relates the two sites.

Identify the two enlarged trees as one tree $Z$. We have two pendant paths of $b$ vertices whose separate removals leave copies of $W$. If they coincide the two marked remainders agree. If $Z$ is a path both attachment vertices are endpoints in the remainders, or both remainders are singletons. Otherwise each removed set is an initial segment from a leaf up to but excluding the first branch, so distinct such sets are disjoint. Neither attachment site can lie in the other removed set. Delete both paths to form a smaller tree $W_0$. Adding back either one gives the same unrooted type $W$. Induction relates the sites in $W_0$. Extend that automorphism to an isomorphism between the two copies of $W$ by mapping the restored paths in order. To see that it also relates the **other** site, use an automorphism interchanging the two sites. Such an automorphism exists in a tree whenever the sites are in the same orbit. Root canonically at the centre, subdividing a central edge if needed, and interchange the two isomorphic child subtrees where their root paths first diverge, using mutually inverse maps. This proves the induction. In particular two leaves with isomorphic deletions are equivalent under a tree automorphism.

**2. A small missing limb.** Suppose two trees of order $N$ are isomorphic unrooted and have the same rooted remainder after removing one child subtree of order $s<N/2$ at their respective roots. Then the removed *rooted* subtrees agree. Indeed list, with multiplicity, the rooted sides of order $s$ obtained by cutting an edge, rooting the side at its endpoint. Every contribution except the removed limb is determined by the marked remainder. An edge strictly inside the limb has a smaller outward side. At an edge of the remainder the side containing the attachment has at least $s+1$ vertices, so any contribution comes from the other side. Subtract to recover the limb. The argument works with a marked attachment anywhere in the remainder.

**3. Comparing trims.** Suppose two multisets of rooted branches have the same sizes with multiplicity. A trim in a smallest branch $A$ of size $s$ yields the same rooted forest as a trim of the other multiset. Then the other multiset agrees except for one branch $B$ of size $s$, and the trimmed branches agree. Indeed the shortened branch of size $s-1$ is strictly smallest. Treat a disappearing singleton as a formal size-zero slot. Here both original multisets have the same cardinality, so the two trimmed lists require the same padding. If $A\ne B$, any other matching trim on the first side must start in a branch of type $A$ or of size $s+1$. In the multiset difference the trim must either remove the excess $A$ or supply the missing $B$ as its shortened result. The multiset steps are formalized in [Centroid.lean](Centroid.lean).

Even without assuming equal size multisets, trims in two **different** starting sizes that both admit matches force equality of size multisets. To see this, count branches of size greater than $j$ for each $j\ge0$. Trimming size $s$ subtracts exactly the unit vector at $s-1$. A nonzero discrepancy between the two count vectors has a unique positive coordinate, fixing $s$. See [Trim.lean](Trim.lean).

**4. Determining a root.** Assume $U(A)=U(B)$ and $F(A)=F(B)$. If the root of $A$ has at least two children, choose a leaf in a smallest child. A matching rooted trim of $B$ forces $A=B$ by tools 3 and 2. For a unary root the unrooted tree and the single component of $F$ already suffice by tool 1. A singleton is immediate. Call the selected leaf a *test leaf*, taking any descendant leaf for a unary root and the vertex itself for a singleton. We will also use the following variant with two or more children. If $F(A)=F(B)$ and $U(P^i A)=U(P^i B)$, the same matching trim suffices. Apply tool 2 at the original root inside the extended tree.

## 2. One centroid

A centroid is a vertex whose deletion leaves no component larger than half the tree. Every tree has either one, with all components strictly smaller, or two adjacent ones separated by an equal split. Indeed, walking toward a component larger than half strictly decreases the size on the forward side until no such component exists. Two centroids must straddle a half-sized side, which also proves the stated alternatives. An edge with a prescribed side of order $s<n/2$ points away from the centroid or centroid pair toward that side. Deleting its near vertex **in** that side leaves a unique component of size $n-s$. Conversely such a large component identifies a fringe subtree of size $s$ at the deleted vertex.

Let $c$ be the unique centroid. Always request $T-c$. Its match gives the unique centroid of $G$, the same branch sizes and the same multiset of unrooted branches. Leaf cards must come from leaves, since they are connected.

### 2a. Every branch has size strictly below $(n-1)/2$

After any leaf trim the centroid remains unique in both trees, so the card match is rooted. Let $A$ be a smallest branch of size $s$. Request its test leaf. By tool 3 the only possible change is $A$ becoming $B$ of the same size, with $U(A)=U(B)$ by subtraction of the other branches. For $s=1$ this settles the question.

If a largest branch has size above $s+1$, request a leaf there. Tool 3 gives equality, since that starting size is neither $s$ nor $s+1$. Otherwise request deletion of the root of $A$. All branches have order $s$ or $s+1$. With only two branches this would force the largest to be at least $(n-1)/2$, excluded here. Thus there are at least three.

The large component of order $n-s$ retains $c$ as a centroid, with one fewer neighbour. It can have two centroids only if the remaining sizes are $s,s+1$. In $G$, deletion of a subtree of size $s$ is either at a branch root or just inside a branch of size $s+1$, leaving a singleton in its place. In the latter case the remaining centroid has its original degree and is unique. Indeed there are at least two other branches of size at least $s$ alongside the new singleton. If any has size $s+1$, the component has order at least $2s+3$. Otherwise its maximum branch size is $s$ and its order is at least $2s+2$. This cannot match. For a branch-root deletion the large component determines the remaining rooted branches. In the two-centroid tie the branches are of sizes $s,s+1$ and the rooted halves are the unchanged large branch and the unary extension of the size-$s$ branch. Cancel the common large branch to compare the smaller ones. Hence if $A\ne B$ the removed branch on the other side must be $B$. The small components give $F(A)=F(B)$, so tool 4 finishes.

### 2b. Exactly one branch $A$ has size $m=(n-1)/2$

Write $R$ for the remainder rooted at $c$, and $B,R'$ for the corresponding pieces in $G$. First suppose every branch of $R$ has size below $m-1$. Request a leaf of $A$. Its card has a unique centroid, so the matching trim must also be in $B$. The shortened branch is identifiable by size $m-1$, giving $R=R'$. Now choose a nonroot leaf $x$ of $R$ with $R-x=A$ as rooted types if one exists, and any nonroot leaf otherwise. Its card has two centroids. The unordered rooted halves satisfy
$$
\{A,R-x\}=\{B,R-y\}.
$$
Either $A=B$ or $R-y=A$. In the latter case the choice of $x$ makes both halves equal to $A$.

If a branch of $R$ has size $m-1$, its other branch is a singleton. Request the root of $A$ and its test leaf. The root deletion has unique large component $U(R)$ of order $m+1$, so it also comes from the root of $B$. Thus $F(A)=F(B)$ and $U(R)=U(R')$. If the nonsingleton branch is $X$, the latter equality compares $U(P^2 X)$ with its counterpart. Since $U(X)$ is known from the centroid card, tool 1 fixes $R$ as a rooted tree. When both are singletons this is automatic. Cancel $R$'s branches in the test leaf match at the unique surviving centroid. This gives the required rooted trim, and tool 4 fixes $A$. This separate case is essential. A size-$m$ branch can shrink into a tie with the size-$m-1$ branch.

### 2c. Two branches $A,D$ have size $m=(n-1)/2$

Here $c$ has exactly two neighbours. The singleton case is immediate. If $A\ne D$ and both roots have at least two children, take a leaf in each branch. Each card splits into two rooted halves. The unchanged branch has a nonunary root and the other half has a unary root, namely $c$. Both original branches must therefore occur in the rival.

If $A\ne D$ and $A$ is unary, take the two branch roots. Each match must remove a branch root by component size. The two observations are $(F(A),U(PD))$ and $(F(D),U(PA))$, read by separating the unique large component. They cannot coincide. Otherwise both roots would be unary, and the unrooted child and its double extension would agree, contradicting tool 1. Thus the two matches use different roots. Align them. For the unary branch the child and its double extension now agree, fixing $A$. The centroid card gives $U(D)$, and $U(PD)$ fixes $D$.

If $A=D$, take a branch root and its test leaf. The large component at the root deletion and the centroid card force the untouched branch to equal $A$ by tool 1. Write $B$ for the other one. We know $U(B)=U(A)$ and $F(B)=F(A)$. A unary root is already settled. Otherwise the leaf card has one nonunary half, the untouched $A$, so if $B\ne A$ the trim in the rival must have been in $B$. Strip the unary root of the trimmed half and use tool 4.

## 3. Two centroids, unequal rooted halves

Let $n=2m$. Write $A,D$ for the two order-$m$ halves rooted at the endpoints of the central edge. Deleting either centroid gives a unique component of size $m$, certifying a central edge in any rival. In a leaf card the unique centroid is the endpoint on the untrimmed side. If this endpoint had at least two children, the trimmed branch of order $m-1$ is distinguishable from every other child, which has order at most $m-2$. The card therefore recovers the unchanged half as a rooted tree.

If $A\ne D$ and both roots have at least two children, request one centroid and one leaf in each half. The two intact rooted types must both occur.

If $A$ is unary, request both centroids. Their cards are $(F(A),U(D))$ and $(F(D),U(A))$. If they were equal, both roots would be unary and tool 1 applied to their children gives $A=D$. Thus they match different vertices. Align them. We know both $U$ and $F$ for each half, which fixes each unary half. If $D$ has at least two children, request its test leaf. The centroid of that card has degree two, so the unchanged half must be the unary $A$. Cancel its child from the centroid's branches to obtain a rooted trim of $D$. Use tool 4.

## 4. Equal halves with branching roots

Let both halves be $A$, with $k\ge2$ children at the root. Choose a smallest child $C$ of size $s$. Request a centroid, the root of $C$, and the test leaf of $C$. If $s=1$, the last two coincide, so also request a leaf in a largest child.

The first card certifies a central edge. By the leaf observation in Section 3 the rival must have halves $A,B$. Suppose $A\ne B$. Then **every** requested leaf must be matched by trimming $B$, and the rooted trims agree. The centroid observation gives at least one of
$$
U(A)=U(B),\qquad F(A)=F(B),
$$
according to which endpoint was removed in the rival.

For $s=1$ a matching size multiset of children already fixes the singleton by tool 3. If a larger child occurs, the second leaf forces this size equality by the two-size part of tool 3. Otherwise $A$ is a rooted star. A different $B$ must have the same underlying star and be rooted at a leaf. A rooted trim of $A$ has $k-1$ root children and one of $B$ has just one, so $k=2$. This is exactly the stated six-vertex pair.

Suppose $s\ge2$. The matching trim shows that the root of $B$ has at least $k$ children, as the root of $A$ loses none. In $T$ delete the root of $C$. The large component has order $2m-s$, and has a **unique** edge splitting it into sizes $m$ and $m-s$. The central edge does so. The untouched half has largest child at most $m-1-s$, since there is at least one other child of size at least $s$. Within the trimmed half every proper child is smaller than $m-s$ as well.

In $G$ the matched deletion removes a fringe subtree of size $s$. Its surviving central edge necessarily realizes the same split in the large component. Thus the intact half is rooted $A$, and the trimmed side is rooted $A$ with $C$ removed. Its root now has $k-1$ children. It follows that $B$ had exactly $k$ and the removal was a direct child $C'$ of size $s$. The small components give $F(C)=F(C')$.

If $U(A)=U(B)$, the common rooted remainder and $s<m/2$ settle the claim by tool 2. Otherwise $F(A)=F(B)$, so $U(C)=U(C')$. Since $s$ is smallest, the test leaf match singles out the shortened child of size $s-1$. More explicitly, if the rival trims a different copy of a size-$s$ child, cancelling the untrimmed entries forces that copy to have type $C'$ unless $C=C'$. Apply tool 4 to $C,C'$.

## 5. Equal halves with a central path

For the even path take positions 1, 2 and 3 from one end, stopping at the first centroid. A nonpath rival matching the first card is a spider with arms $1,b,c$ where $b+c=n-2$. To match position $j=2$ or $3$, the degree-two deletion must be adjacent to the fork to give two paths. An arm must have length $j$ or $n-j+1$, and the latter exceeds $n-3$. At order four length two is impossible. Otherwise both lengths two and three would be required, giving odd order seven.

In the remaining case write the equal halves as $P^d U$ with $d\ge1$. The root of $U$ is the first fork, with $k\ge2$ children. Put $p=|U|$. There are $2d$ internal path vertices between the two copies of the fork. Choose a leaf $x$ on one side as follows.

* If $U$ has exactly two descendant leaves, it consists of two paths from its root. Take a deepest leaf.
* Otherwise take a deepest leaf within a smallest child of $U$.

Request $x$, a fork and the next path vertex toward the other fork. **One substitution** is needed. When $d=2$ and the parent of $x$ has degree three in $T$, replace the path-neighbour request by a centroid request. Reflection permits either choice of fork and either choice of centroid.

The leaf match lets us label $G$ as $T-x$ with one leaf reattached somewhere. Indeed, a matched deletion in another tree removes the same number of edges, so the missing vertex is a leaf in both trees. Extend the card isomorphism by matching the missing vertices. This is [Reconstruction.leaf_completions](Leaf.lean). Call the trimmed fork $w_0$ and the untouched fork $w_1$. The fork card has one large component of size $p+2d$ and the smaller components $F(U)$. Its match must be at a vertex of degree $k+1$ on the size-$p$ side of an edge splitting off exactly $p$ vertices, adjacent to that edge.

### Reattachment within either end piece

Reattachment in the opposite copy of $U$ makes the two end orders $p-1,p+1$. No proper limb there can reach $p$ because the old largest limb had order at most $p-2$. The only possible $p$-side ends at an internal path vertex of degree two. Thus a fork match is impossible.

Reattachment in the trimmed copy produces another rooted tree $V$ of order $p$. Now the only size-$p$ sides are the two whole ends. Deleting a fork therefore gives either $F(U)=F(V)$ or
$$
U_{\rm un}(P^{2d}U)=U_{\rm un}(P^{2d}V),
$$
where $U_{\rm un}$ denotes forgetting the root to avoid confusion with the end piece $U$.

Deleting a path neighbour separates sizes $p,p+2d-1$, so a match is at a path neighbour of one end or the other. It gives unrooted equality of $P^i U,P^i V$ for $i=0$ or $2d-1$. When the substitute centroid is requested, the central edge still splits evenly, and the corresponding exponents are $d-1$ or $d$. Each possible $i$ is less than $2d$. Thus two extension equalities suffice by tool 1.

If instead $F(U)=F(V)$, the reattachment itself supplies a matching rooted trim. When $x$ lies in a smallest child use the extended version of tool 4. In the two-path case both child components of $V$ are paths of the prescribed orders. Rooting either path away from an endpoint would introduce an extra branch vertex in $P^i V$ compared to $P^i U$, impossible even at $i=0$. Thus $V=U$.

### Reattachment on the central path

Number its internal vertices $t_1,\ldots,t_{2d}$ from $w_1$ toward $w_0$, and suppose the new leaf is added at $t_r$. The only possible fork match is $w_1$. Indeed a second side of order $p$ can consist of the trimmed end and one plain path vertex, but that vertex has degree two. The new branch at $t_r$ has at least $p+1$ vertices on its side in either direction, counting the leaf. No proper limb of either end reaches $p$.

After deleting $w_1$, the large component is obtained from $R=P^{2d}U$ by moving $x$ from its parent $v$ to $t_r$. It is isomorphic to $R$. The two attachment sites must be equivalent in $R-x$ by tool 1 with extension one.

If $r>1$, $t_r$ has degree two in $R-x$, hence $v$ had degree three before the trim. When $v\ne w_0$, its other child must be a leaf by maximal depth in the chosen child. When $v=w_0$ and the two children are single leaves the same conclusion holds. If $v=w_0$ and its other child contains a fork, $v$ and $t_r$ are distinct positions on the same pendant path of a tree with a branch vertex. No automorphism can interchange them, since their distances from the terminal leaf of that path differ. The remaining possibility, two paths of unequal lengths with $x$ on the shorter singleton, was excluded by the deepest-leaf choice. Consequently $t_r$ must be adjacent to a leaf in $R-x$. This forces **$r=2$** since $t_1$ becomes a leaf and $w_0$ still has degree at least two.

For $r=1$, the parent $v$ had degree two, so the path-neighbour card was requested. For $r=2,d=2$, the parent had degree three and the centroid was requested. There is no equal split in that rival. From $w_1$ the side sizes jump from $p+1$ to $p+3$ at $t_2$, skipping $p+2$. This rules out the substitute case.

It remains to check the path-neighbour card, with components $U$ and $P^{2d-1}U$ after forgetting roots. The deleted vertex must be degree two and immediately outside a side of order $p$. There are at most two choices.

1. Delete $t_1$ next to the intact end. This is unavailable for $r=1$ since $t_1$ now has degree three. For $r=2$, $t_2$ loses an edge in this deletion and has degree two. The far component has **one fewer** branch vertex than $P^{2d-1}U$ because $v$ lost its leaf.
2. Delete $t_{2d-1}$ next to the trimmed end plus $t_{2d}$. The latter side must have size $p$, so it cannot contain the new leaf. For $d=1$ the candidate is already covered by choice 1 or the size is wrong. For $d\ge2$ and $r=1$, or $d\ge3$ and $r=2$, the large component retains $w_1$ with its full end piece and retains $t_r$ with degree three. It has **one extra** branch vertex. The case $r=2,d=2$ used the centroid instead.

This exhausts the reattachments in the proposed proof. $\square$

## 6. Why two types can fail

Join two degree-three vertices by an edge and give each two arms of length two. The resulting tree has ten vertices and three deletion types, according as the omitted vertex has degree one, two or three. Each pair occurs in a different rival. The rows below give parents of vertices $1,\ldots,9$ in order, with vertex 0 the root. Join each vertex to its listed parent.

| Tree | Parent list | Types matched by omitted degree in the target |
|---|---|---|
| Target | 0, 0, 2, 0, 4, 1, 6, 1, 8 | 1, 2, 3 |
| First rival | 0, 1, 2, 3, 0, 5, 6, 5, 8 | 2, 3 |
| Second rival | 0, 1, 2, 1, 4, 0, 6, 7, 0 | 1, 3 |
| Third rival | 0, 1, 2, 1, 0, 5, 6, 0, 8 | 1, 2 |

[Sharp.lean](Sharp.lean) proves that these are trees, separates each rival by the absence of adjacent forks each with two continuing arms, and checks the explicit permutations for the matched cards. Its conclusion quantifies over **all** pairs of target vertices, allowing the same vertex twice. Requiring two distinct matching vertices for two copies of one type is a different question. The first rival has a different degree-square sum, so this lower bound does not settle the two-type question with energy supplied.

Conversely, request deletions of vertices $3,0,2$, in that order. Delete leaf $3$ first. Any rival arises by attaching $3$ at some surviving vertex $b$. The card at $0$ is two disjoint edges and a five-vertex path. In particular there are no isolated vertices, the maximum degree is two, and there is a degree-two vertex with two degree-two neighbours. Checking those conditions for a deletion of a degree-three vertex leaves only $b=2,5$. In the card at $2$ every nonisolated leaf has a degree-two neighbour. At $b=5$ no deletion of a degree-two vertex has this property. So $b=2$, which recovers the original tree. [Ten.exact_three](Ten.lean) verifies both directions against arbitrary rival trees on the ten vertices.

## 7. Two further checks independent of the proposed upper bound

**The possible rival at order six.** Label the central edge $01$ and the two pairs of leaves $2,3$ and $4,5$. Delete $2$ and try each of the five reattachments. A matching deletion of a degree-three vertex must leave two isolates, so the new neighbour of $2$ can only be $0$ or $3$. The former restores the double star, the latter gives the spider. [Six.lean](Six.lean) proves this classification. [Statement.lean](Statement.lean) supplies all six card maps into the spider. Two cards of one type may use the same omitted vertex in the spider. This is why a deck with multiplicities would pose a different problem.

**A two-card criterion of arbitrary order.** Suppose $c$ has degree at least two. Every vertex outside its closed neighbourhood is a leaf whose neighbour has degree at least three. If some leaf $z$ has the property that $T-z$ has no vertex of degree two, then $T-c$ and $T-z$ identify $T$ among trees.

To prove this, align the first card and call the missing vertex of the rival $c'$ under that alignment. Its degree equals that of $c$. If it acquires a new neighbour $i$, that neighbour was a leaf outside the closed neighbourhood. Now $i$ has degree two. Neither of its neighbours can be a leaf. One is $c'$, and the other had degree at least three before the deletion of $c$, so retained degree at least two. Thus $i$ still has degree two after **any** leaf deletion. This contradicts the second card, whose missing vertex must also be a leaf. There are no new neighbours, and equality of degrees makes the first alignment an isomorphism of trees.

In particular this works if every vertex outside the closed neighbourhood is a leaf, there is no degree-two vertex, and $z$ is adjacent to a vertex of degree at least four. The supporting vertex of a distant leaf cannot itself be a leaf, by connectivity. Only the support of $z$ loses degree when we delete $z$. See [Reconstruction.radius_two and Reconstruction.no_twos](Radius.lean).

## 8. When two cards force the degree distribution

This argument uses only degrees in the surviving forests. It provides a second family for the three-type statement without the centroid analysis. All results in this section are proved for finite simple graphs satisfying the tree hypotheses in [Support.lean](Support.lean).

**Theorem.** Let $z$ be a leaf with parent $a$ of degree $d$. Suppose $w$ has no neighbour of degree $d$. Then the two unmarked types $T-z$ and $T-w$ force the entire degree distribution of any tree supplying them. In particular, two leaf cards with different parent degrees suffice for this conclusion.

**Proof.** For $k\geq0$ put $M_k(T)=|\{u\mid \deg_T(u)>k\}|$. Write $A_k(T,x)$ for the number of neighbours of $x$ having degree $k$ in the card $T-x$. We have

$$
M_k(T)=\mathbf{1}_{\deg_T(x)>k}+M_k(T-x)+A_k(T,x).
$$

Only neighbours of $x$ lose a unit of degree, and only a drop from $k+1$ to $k$ changes the count among survivors. A matched deletion in a rival tree $G$ removes a vertex $x'$ of the same degree, since both trees have the same order and the same number of edges. Cancelling the two observable terms gives

$$
M_k(T)-M_k(G)=A_k(T,x)-A_k(G,x').
$$

Take $k=d-1$. With $x=z$ the right side is nonnegative, since the target has one such neighbour and the rival leaf has just one neighbour in total. With $x=w$ the right side is nonpositive, since the target has none. Therefore both differences vanish. The parent of the rival's deleted leaf has residual degree $d-1$ too. The two leaf deletions now give the same correction for **every** threshold, so all $M_k$ agree. Equivalently, the degree distributions agree. This also forces equality of the sums of squared degrees. $\square$

**Two-card reconstruction.** If no surviving vertex had degree $d-1$ in the original tree, only $a$ has that degree in $T-z$. The two cards above identify the tree, since we have located the attachment site. For example, start with a vertex supporting three pendant leaves and one path of any positive length. Choose one of the three leaves as $z$ and the degree-four vertex itself as $w$. No degree-three vertex occurs. This gives examples of unbounded diameter.

**Three-card reconstruction.** More generally suppose some $c$ satisfies the following condition. In $T-c$ the degrees of former neighbours of $c$ are disjoint from the degrees of all other surviving vertices. Then $T-c,T-z,T-w$ identify $T$. Indeed, the degree distribution and the card at $c$ now fix every $A_k(T,c)$. In each residual degree class, either all or none of its vertices must be neighbours of the omitted vertex. The card isomorphism therefore preserves the entire missing adjacency list. Extending it to the omitted vertices proves the claim. The roles of $c$ and $w$, or $c$ and $z$, may coincide.

For example, take two degree-three forks each supporting two leaves and join the forks by a path of length two. Choose the middle vertex as $c$, a leaf as $z$, and its fork as $w$. The fork sees degrees $1,1,2$, so it misses degree three. Deleting $c$ gives two three-vertex paths, and the two vertices of residual degree two are exactly the attachment sites. This illustrates a sufficient choice, without claiming minimality.

**Necessary condition for unequal energy.** Suppose every type of $T$ occurs in $G$, yet the sums of squared degrees differ. For every leaf-parent degree $d$ of $T$, **every vertex of $T$ has a neighbour of degree $d$**. Otherwise the first theorem applies. In particular all leaves have the same parent degree, and the vertices of that degree form a total dominating set. The six-vertex double star meets this condition.
