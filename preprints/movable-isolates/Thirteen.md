# 3. A matching forces the alternating group on thirteen labels

**Working draft.** Retain the assumptions and notation of [Exterior.md](Exterior.md). In particular $d=3$, the threshold tree is a four-vertex path with a single additional leaf at each vertex, and exactly one flexible label is blank. The membership of $O$ is canonical in a full parent. Write $p(v)=\deg_{G[O]}(v)$ and
$$
 D=\{v\in O:p(v)=4\}.
$$
We study the specific additional hypothesis **$G[D]$ contains an edge**. No argument here establishes that this happens in every rival.

A blank on $O$ has no contact with $R\cup F$. A blank on $F$ is the unique one of the five labels without a path contact. A blank of $O$ in $D$ lies in $I$ and has total degree four. An occupied member of $D$ has total degree five.

## 1. An edge in $D$ carries precisely one path contact

Let $xy$ be such an edge. The two ends cannot both be blank since they would then be adjacent threshold isolates. First assume $x$ blank and suppose $y$ has an $F$ contact $s$. Choose the leaf assignment so $s$ is the blank on $F$. The exterior is unchanged. Delete $xy$. The residual degrees to raise are three and four.

If $y$ is raised, a different degree-three endpoint is required for a different completion. The label $s$ already meets $y$. Either path tip would acquire frozen degree two, which is forbidden. Hence only the original completion raises $y$.

Otherwise $y$ enters the threshold and another degree-four vertex $v$ leaves. If $v$ is a path vertex or an occupied leaf, it has a neighbor in $R$. That neighbor loses $v$ internally, gains no edge to $y$, and cannot be the endpoint being joined to $v$ since it already meets $v$. Its frozen degree becomes two. If $v$ is a threshold isolate, no old internal edge is lost, while the retained edge $ys$ becomes internal. Both cases are impossible. This contradicts cancellation. Thus when $x$ is blank, $y$ must carry $A$.

This argument excludes an $F$ contact on either end in any supported word. If the other end is occupied, erase its letter. An alternative makes it blank while retaining the specified $F$ contact. Both ends cannot carry $A$ either, since disjoint replacement of the four $A$ positions would make them both blank. Thus $xy$ always has exactly one $A$ and one blank.

Swapping these two letters is forced and negates the coefficient. Indeed erase the $A$. Any completion must fill one end of this edge. If two edges shared an endpoint, swapping on one of them would violate the rule on the other. Thus $G[D]$ is a matching together with possible isolates. All four path contacts are equivalent under the exterior action inducing $S_4$ on $R$. Once one lies on a matching edge they all do. There are exactly four edges.

## 2. What can repair a matching edge?

Let $U$ consist of the eight matched vertices and the five members of $F$. Write $W=V\setminus(R\cup U)$. The only edges within $U$ are the four matching edges. Indeed the matched ends are all path contacts or blanks, and none can also touch $F$. Every member of $U$ has exactly three neighbors in $W$. All neighbors in $W$ of matched vertices have $p\ge5$ since the matching uses up the degree-four edges at each matched end. Every neighbor in $W$ of $F$ also has full degree at least five.

For one path vertex $r$, write $a$ for its $A$ contact, $b$ for the mate of $a$, $c$ for the leaf at $r$, and $t$ for the blank in $F$. The edges of interest are $ra,ab,rc$. Cut $ab$. The residual degree-three candidates are $b,t$ and the two path tips. The degree-four candidates are $a$, the two middle vertices, the four occupied leaves and the other threshold isolates.

**All supported restorations are among $ab,at,cb,ct$.** If $a$ is raised, a tip cannot gain an exterior edge, since frozen degree two is forbidden. This leaves $ab,at$. If $a$ is not raised it enters the threshold and another high label $v$ exits. A threshold isolate cannot be $v$ since this would add the internal edge $ra$ with no loss. Every path neighbor of $v$ other than $r$ would gain frozen degree from one to two. Such a neighbor cannot also be joined to $v$ by a new edge. A middle vertex has two path neighbors, so $v$ must be the leaf $c$ at $r$. The endpoint $r$ already meets $c$, and the other tips cannot gain exterior degree. This leaves $cb,ct$.

In these four configurations the chosen edge is the matched pair. Its endpoint in $\{a,c\}$ is the contact of $r$, and the other of $\{a,c\}$ is the leaf. The remaining member of $\{b,t\}$ is the flexible blank. To verify this description, the four old path vertices still have frozen degree one. Any promoted former leaf or flexible blank has retained its three neighbors in $W$. The new matched endpoints therefore have internal degree four in the new $O$, with their mutual edge as the fourth edge. The other three pairs persist. The set $U$, all its incidences to $W$ and the graph on $W$ are unchanged. At least one of the three alternatives must be supported.

## 3. The exact extension group

Forget the path, all contacts at $R$, and the four matching edges. Keep $U,W$ distinguished, the graph on $W$, and every incidence between $U$ and $W$. Let $\Gamma$ be the permutation group on $U$ induced by automorphisms of this structure. Equivalently, a permutation of $U$ belongs to $\Gamma$ if some automorphism of the graph on $W$ carries the thirteen neighborhoods accordingly. No faithful action on $W$ is required.

**Claim.** $\Gamma=A_{13}$.

The independent $A_5$ on $F$ fixing $R$ from [Reduction.md](Reduction.md) fixes all eight matched labels pointwise. Each $A$ contact is identified by the path vertex it meets, and its mate by the unique matching edge. The induced transformations preserve the structure just defined. Thus $\Gamma$ contains the alternating group on the five labels of $F$, fixing the other eight.

Apply the same argument in an alternative completion of $ab$ from Section 2. It puts the alternating group on a second five-set into the **same** $\Gamma$. The two five-sets overlap in at least three labels, and their union contains at least one of $a,b$. Alternating groups on two sets with at least two common labels generate the alternating group on the union. For example, use the 3-cycles based at two common labels, which generate the alternating group on the combined set.

To bring in both endpoints one also has an element of $\Gamma$ interchanging $a,b$, preserving $F$ setwise, and fixing the six other matched labels. To see this, swap the $A$ contact on this one edge, keeping it assigned to $r$. The word equation negates the coefficient. Transpose two of the five leaf labels in the assignment to negate it again. The new graph is therefore a labeled copy of the same parent. An isomorphism preserves $R,F,O$ setwise and permutes the four pairs according to its action on $R$. Compose with a symmetry of the target exterior inducing the inverse permutation on $R$. The latter preserves the assignment of contacts to path vertices in the target. The composite is an automorphism of the reduced structure on $U,W$, and on the matched vertices it performs exactly the desired swap. Its action on $F$ may also be nontrivial. The composite need not preserve the path or the leaf assignment.

Conjugating by that element brings the other endpoint into the generated alternating group. Repeat for all four pairs, each time using the original five-set. This proves $A_{13}\le\Gamma$. If $\Gamma$ also had an odd permutation, it would contain a transposition on $F$ fixing the matching pointwise. Such a lift would preserve the original exterior while acting oddly on $F$ and fixing $R$, contrary to [Reduction.md](Reduction.md). This proves the claim.

## 4. The cost of extension through a graph

The thirteen neighborhoods in $W$ are disjoint. Any two of their labels can be carried into $F$ by $A_{13}$ and the five neighborhoods of $F$ were disjoint by [Exterior.md](Exterior.md). Thus 39 vertices are occupied by thirteen triples. Write $B$ for the rest of $W$.

Suppose $|B|<13$. Consider the automorphisms of $W$ preserving the family of thirteen triples. They induce exactly $A_{13}$ on that family, by the definition of $\Gamma$ and the distinctness of the triples. The subgroup fixing $B$ pointwise still induces $A_{13}$. Its image is normal in $A_{13}$ and cannot be trivial since otherwise the quotient acting on $B$ would have order at least $13!/2>12!$.

Color the 39 vertices by their exact neighborhoods in $B$. By the [triple extension lemma](Triples.md), a colored graph on thirteen triples admitting the alternating action on the triples admits the symmetric action. The odd lift extends by the identity on $B$, contradicting $\Gamma=A_{13}$. Therefore
$$
 |B|\ge13,\qquad |V|=4+13+39+|B|\ge69 .
$$
This bound is conditional on the edge in $D$. The independent case and the existence of a compatible exterior in the matching case remain open here.
