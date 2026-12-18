# The one-hub orbit threshold

Private proof · 15 December 2026

Let $b\ge3$, $d=b-1$, and $r\ge\max(6,2b-1)$. A placement consists of a selected point $x_i$ and an **unordered** $d$-set $U_i$ for each branch $i=1,\ldots,r$, all disjoint. There are $k$ vacant positions $P$ in a set of $m=br+k$ points. Let $F$ be a nonzero real array on these placements satisfying

* sign under permutations of branches,
* zero sum over the $b$ choices of the selected point of any one fixed occupied block,
* zero sum over all fillings of a missing unselected slot.

Assume a group $G$ of permutations of the positions preserves $F$ and is transitive on positive placements. These are exactly the local hypotheses obtained in the [one-hub named-graph reduction](../2026-12-15_gnomon-hub-bridge/INDEX.md). There is no assumed ordering of unselected points and no assumed section of an alternating quotient.

**Theorem.** The exact existence conditions in this range are
$$
 \boxed{\quad k\ge b-1\quad(b\text{ odd}),\qquad
              k\ge r+b-2\quad(b\text{ even}).\quad}
$$

In fact, for $k<r+b-2$ every solution under these hypotheses is the odd-width construction of [HubOrbits §2](HubOrbits.md) with $k-(b-1)$ globally unused points. The active classes have sizes $2r+1,r+1,\ldots,r+1$, with $b-2$ copies of $r+1$. At $k=r+b-2$ there are solutions with all positions active, also in odd width. A named simple graph with auxiliary vertices can realize the threshold and equality of the mark and hub incidence families. Neither the threshold nor the example handles all interior cards.

For example $b=4,r=7$ passes the linear hub test with $k=4$ and fails it for $k=3$. A positive graph orbit requires $k\ge9$, which is attained for the specified incidence families.

## 1. Force lifts fixing every spare

Assume $k\le r+d-2$. Normalize all supported coefficients to $\pm1$. This is possible by transitivity and branch sign. Erasing a selected slot also gives zero, by summing the choice equation over candidates and using unselected erasure on the other terms. Write $B_i=\{x_i\}\cup U_i$. On a positive base, every even permutation of the branches lifts to a position permutation respecting the selected points and the unordered groups. This follows directly from transitivity. Let $D$ be the preimage of this $A_r$ in the setwise stabilizer of the branch system with selections.

Fix $i$. In the preimage of the $A_{r-1}$ fixing this branch, take the subgroup $D_i$ fixing $B_i$ pointwise. It still maps onto $A_{r-1}$. The image is normal and loss of the simple quotient would require it to be a section of $S_d$, which is impossible by order. Here $r-1\ge5$ and $r-1>d$.

Choose an inclusion-minimal subgroup $M\le D_i$ still surjecting onto $A_{r-1}$. Every nontrivial $M$-orbit on $P$ has size at least $r-1$. Indeed a point stabilizer on such an orbit is proper, hence has proper image by minimality. Its index is at least the index of its image, which is at least $r-1$ by simplicity and $|A_{r-1}|>(r-2)!$. Since $k<2(r-1)$ there could be only one nontrivial orbit $O$, and $M$ would fix its entire complement in $P$ pointwise.

Suppose $O$ exists. Freeze the selected point and all the other branches, and regard the remaining function as a function of $d$-subsets of $U_i\cup P$. It is invariant under $M$, since the other branches undergo only an even permutation. For any $(d-1)$-set in $U_i\cup(P\setminus O)$ all completions by a point of $O$ have the same value. Here pointwise fixation of the complement is essential. If nonzero they contribute absolute total $|O|$, and the other $k+1-|O|$ terms cannot compensate.
$$
  2|O|\ge2r-2>r+d-1\ge k+1.
$$
They must all be zero. The restriction to $U_i\cup(P\setminus O)$ therefore retains every unselected erasure and the nonzero base. But it has at most $k-(r-1)\le d-1$ spare positions. Inclusion-exclusion at a supported $d$-set forces a disjoint supported $d$-set, impossible. This argument only restricts rows whose fixed members avoid $O$. There is no assumption that all other partial fillings still have the original stabilizer.

Thus $M$ fixes $P$ pointwise and induces $A_{r-1}$. Its containment in the pointwise stabilizer of $P$ in $D$ and normality of that latter image in $A_r$ give the full $A_r$ fixing $P$ pointwise. The subgroup $M$ need not be isomorphic to its simple quotient.

## 2. Obtain permutations supported on three blocks

On any specified $b$ blocks, the subgroup fixing all outside points and permuting those blocks with selections respected acts transitively on the $b$ blocks. Start with the preimage of their $A_b$ in the lifts fixing $P$ pointwise. A loss of the entire group on passing to the kernel of the outside action would require $A_b$ as a section of $(S_{b-1})^{r-b}$. This is impossible by simplicity and order when $b\ge5$, by the 2-group obstruction when $b=3$, and when $b=4$ because a section of $S_3^t$ has a normal 3-subgroup with elementary abelian 2-quotient and $A_4$ does not. A nontrivial normal subgroup of $A_4$ contains the transitive four-group. This is enough.

Take two sets of $b$ blocks meeting in just one block $B_i$ and lifts $a,c$ on them carrying $i$ to $j$ and $h$, respectively. This is possible with any given distinct $i,j,h$ because $r\ge2b-1$. The supports meet in precisely $B_i$. The commutator $aca^{-1}c^{-1}$ equals the product of disjoint three-cycles
$$
 \prod_{v\in B_i}(v\ a(v)\ c(v)).
$$
Both maps move the entire intersection outside itself. The formula follows by applying the product to these three sets of points, and every other point is fixed. Hence any three specified blocks admit a cyclic transport supported exactly on them. The internal orders can be arbitrary.

## 3. Point components of size at least $r+1$

Call a spare $w$ active at this base if some one-point replacement by $w$ has opposite sign. Take such a replacement in block $i$. Every block admits an opposite replacement by this same $w$, since the even block lifts of §1 fix $w$. For a replacement in block $j$, correct its negative sign by an odd permutation of the branch labels. Transitivity gives a transporter from the base. Conjugating the permutations of §2 by this transporter gives cyclic transports on any three of the **modified** blocks, with support exactly their union. The correction permutes labels only.

Fix a target old block $B_h$. Choose $i,j,h$ distinct, with a replacement by $w$ in each of $i,j$ separately. Take disjoint triples of block indices, the first containing $i,h$, the second containing $j$. This uses $r\ge6$. In the first modified system choose a cycle sending the modified block $i$ to $B_h$. In the second choose a cycle on the second triple. Their supports intersect in exactly $\{w\}$. Their commutator is a pure three-cycle joining $w$ to a point of $B_h$ by the same formula. Thus the component of $w$ in the hypergraph of pure three-cycles of $G$ meets every old block and has size at least $r+1$.

Call components of size at least $r+1$ large. These components are permuted by $G$ and support their full alternating groups. **Every occupied point belongs to a large component.** Indeed erasing it gives an opposite filling by a spare, including for a selected point by the derived erasure. In that modified placement the vacated point is itself an active spare, with the reverse move. Correcting the branch sign makes a positive base to which the same proof applies. The component system belongs to $G$, independent of the base.

## 4. Uniform counts eliminate all cross-class replacements

The number of large components is less than $r$, since
$$
 m\le (b+1)r+b-3<r(r+1).
$$
In the even branch lifts we can therefore pass to the kernel on the large components and still realize all $A_r$, by simplicity and order. For each large component $C$, both $|C\cap U_i|$ and $\mathbf1_{\{x_i\in C\}}$ are independent of $i$. This holds at **every** supported placement by transitivity and branch sign. Consequently any two supported placements related by a one-point replacement have the same class for the old and new point. Otherwise the counts would change in just one block. The same argument applies to a change of selected point within a block.

Consider only components containing occupied points at the base for now. Each such component is large and contains a spare by erasure and the preceding count argument. It contains **exactly one** spare. If $x\to w$ is an opposite replacement and there are two spare points in the component, compose the transposition $(x\,w)$ on the right with a transposition of two original spares in the component. This is an even permutation with the same effect on the placement, a contradiction. No $U_i$ can contain two members of the component either. Their transposition at the base gives the same parity correction. These arguments only use the alternating group on the component.

There is a single component $C$ containing all selected points by the uniform counts. Choice sum requires an opposite choice in the same component, so each $U_i$ contains one further $C$ member. Each other occupied component provides one point to every $U_i$. Thus there are $d$ occupied components, of sizes $2r+1$ and $r+1$ repeated $d-1$ times. The remaining $k-d\le r-2$ points cannot contain any large component, proving in particular that no wholly vacant large component exists. These remaining points stay unused in all supported placements. This last count is needed before claiming that the active system is invariant.

The supported placements are now exactly the role lists in [HubOrbits §2](HubOrbits.md). For detail, each occupied component has a single spare. For any occupied point, erasure and the count argument force the swap with that unique spare to negate the coefficient. Such moves connect every permutation of roles in that class by the star transpositions through the vacant role. The argument remains valid at each successive supported placement. Hence all compatible placements occur, with the product of the class signs. A branch exchange costs $d+1=b$ transpositions. It must negate the coefficient, proving that $b$ is odd. The converse below the threshold is the odd construction with unused points appended.

## 5. Equality model with a private unselected point

At $k=r+d-1$ take one class $C$ of size $2r+1$, another $d-2$ classes of size $r+1$ and $r$ private classes of size two. The word private refers to their assignment at a placement. All bijections of the private classes to the labelled branches are allowed.

* Each branch selects one $C$ point and uses another unselected $C$ point. It also uses one unselected point in every other common class and one point in its assigned private class.
* Each class has exactly one unused member. In each common class list the selected roles if any, then the unselected roles in branch order, then the spare. In each private class list the used and unused points.
* Multiply these list signs and also $\mathrm{sgn}(\pi)^{d+1}$, where $\pi$ sends the branch indices to their assigned private classes in a fixed order. Give all other placements coefficient zero.

A branch exchange costs $d$ transpositions in the common lists and the additional factor $(-1)^{d+1}$, hence negates the value. An erasure forces the former class (the other branches have already used their private classes). The two completions have opposite signs. Choice has the two $C$ possibilities. Permutations inside all classes and permutations of the private classes act transitively on the support and change its value by the product of the corresponding signs with the indicated exponent. The kernel is transitive on positives. Every point is active. For odd $b$ this proves sharp failure of the smaller-range rigidity. For even $b$ it establishes sharp existence. Extra points may be omitted everywhere.

For mark and hub incidence agreement add one further $C$ member as an unused hub neighbor, appended to its list. Unused nonneighbors are still exactly the $k$ spares described above. The marked selected cut can exchange with that extra $C$ member. The hub cut to the extra member exchanges it with the unused $C$ nonneighbor. The unselected cuts and the occupied hub cuts are exactly as before. Every nonempty row therefore has two opposite completions. The same extension works for the odd minimum-spare construction. Realize the signed action by the terminal gadget of [Modules §4](Modules.md), with names at the marks and a common hub. For the single nonneighbor pool fix the unused hub neighbor. This recovers the stated table. No other terminal role is dropped.

The threshold is sharp for these families of incidence cards. It does not rule out sharper restrictions in a graph whose interior cuts must also agree. The even-width result here concerns one selected point, materially different hypotheses from full internal alternation in [Rigidity.md](Rigidity.md).
