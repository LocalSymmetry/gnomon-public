# Alternating tensor columns and the cost of excluding odd graph symmetries

**Working draft under review · LocalSymmetry / Gnomon · 16 December 2026**

A silent tensor reveals its maximal alternating columns from the positions that can be blank together. A separate group argument shows how local alternating actions propagate across overlaps. The question for graphs is whether every even permutation of a distinguished set can extend while every odd permutation fails.

**Proposed orbit bound.** Let a finite structure with unary and binary relations have a distinguished sort I of n ≥ 13 labels. If its full automorphism group induces exactly Aₙ on I, some orbit outside I has at least

```math
2\binom n4
```

elements. In particular, the obstruction has to occur within one orbit. Adding arbitrarily many smaller orbits cannot produce it. A second version, for fixed arity r, gives a superpolynomial lower bound as n grows.

For the matching case of the [movable-isolates working draft](https://github.com/LocalSymmetry/gnomon-public/tree/73c870ca4121b0b977d78cb7a764281ef6fe948a/preprints/movable-isolates), this would raise the order bound from **69 to 1,486** after removing common isolates. It leaves the independent case and the general edge reconstruction conjecture open.

**Status.** Lean has checked the tensor criterion, generation by overlapping alternating subgroups, simultaneous kernel restrictions, and one-block correction for binary relations under explicit hypotheses. Sections 3–6 are a written proof for review. In particular, the induction for overlapping supports, the orbit bound and the application to reconstruction have not been checked end to end by Lean.

See the [formal scope and replay instructions](README.md) for the boundaries of the Lean check.

## 1. A tensor criterion using only the blank positions

Take a finite set X of positions and letters from C with a separate blank □. A coefficient array f on words is *silent* if every insertion sum below is zero for every residual word v and letter c. Extend by zero outside any prescribed content.

```math
\sum_{i:\,v_i=\square} f(v[i\leftarrow c])=0.
```

**Theorem.** For distinct x and y, if no supported word is blank at both positions, their transposition negates every coefficient. The converse holds if a + a = 0 implies a = 0. Apart from the latter condition, the zero-sum formulation only needs an additive commutative monoid.

```math
\big(\forall w,\ w_x=w_y=\square\Rightarrow f(w)=0\big)\quad\Longleftrightarrow\quad\big(\forall w,\ f(w)+f(w\circ(x\,y))=0\big).
```

**Proof.** Every nonzero silent array has a supported word blank at any prescribed position x. If the position is occupied in a supported word, erase its letter. Another insertion must be nonzero because the original term is nonzero. That insertion leaves x blank.

Let g be the sum of f and its transposed array. Relabeling and addition preserve silence. When x is blank, either both positions are blank, or we can erase the letter at y. Every reinsertion away from x and y then leaves both blank and contributes zero. The two remaining terms sum to zero and give g. Thus g vanishes on an entire blank slice and must vanish everywhere. Conversely, a doubly blank word is fixed by the swap, so its coefficient has double zero. Over the field of two elements the four one-letter words in four positions, each with weight one and zero elsewhere, give a silent counterexample to this converse.

**Canonical columns.** Set x ∼ y when the positions coincide or cannot be blank together in the support. This is an equivalence relation. For distinct x ∼ y ∼ z, a word blank at x,z becomes blank at y,z after swapping x,y. Its coefficient is therefore zero by the forward direction. This proves transitivity even with 2-torsion.

Assume henceforth that only zero has double zero and f is nonzero. Each class D is a maximal set on which every transposition acts by sign. No supported word repeats a symbol within a class. The product of the symmetric groups on the classes acts freely on the support, so for finite support

```math
\prod_D |D|!\ \bigm|\ |\operatorname{supp}f|.
```

Over a field of characteristic different from two, with finitely many letters, write V for the space with basis C together with the blank. After ordering positions, the coefficient tensor lies in the image of the following map given by unnormalized signed sums.

```math
\bigotimes_D\bigwedge^{|D|}V \longrightarrow V^{\otimes X}.
```

To see this, take one word per orbit and sum its distinct signed images. No factorial is inverted. The erasure equations impose additional constraints between orbits.

**Matching corollary.** If a blank at x forces the same fixed nonblank letter at two neighbors y and z in every supported word, then y = z. Both are in the class of x and a supported word blank at x exists. In the [degree-four argument](https://github.com/LocalSymmetry/gnomon-public/blob/73c870ca4121b0b977d78cb7a764281ef6fe948a/preprints/movable-isolates/Thirteen.md), the graph-specific blank implication gives this with the letter A. Once other letters are excluded at the endpoints, class distinctness excludes two copies of A directly.

### The remaining coefficients satisfy smaller equations

Fix a partition into candidate columns, a total order on letters and a fixed content with b blanks. Take a field of characteristic different from two. Encode an orbit by a tuple L of letter sets, one set per column. In a column of size t the set has size t if the column is full, or t − 1 if it contains a blank. Write e(L) for the product of the independent signed word sums, starting each column in sorted order with its blank first if present. Distinct tuples have disjoint supports. Every array alternating in the given columns has a unique expansion with coefficients a(L) in this basis.

**Exact reduction.** For each c and each residual tuple R with one fewer c and one more blank, impose the following sum. Its indices j are columns of R with a blank and without c. The notation $R+_j c$ means inserting c into column j and dropping its blank.

```math
\sum_{j}(-1)^{|\{u\in R_j:\,u<c\}|}\ a(R+_jc)=0.
```

These equations are necessary and sufficient for silence. Erasing c from a column that already has a blank gives a residual with two blanks in that column. The summands cancel in pairs by exchanging those two positions. Erasing c from a full column gives the signed residual sum with the sign of moving c past the smaller letters to the blank-first position. This proves the formula on basis vectors. Independence of residual signed sums proves sufficiency as well as necessity. For the given partition to be exactly the canonical one, every pair of different columns must occur together with a blank in each in some nonzero tuple. This condition follows by moving those blanks independently within their columns and using the equivalence relation above.

**Saturation.** When b equals the number of columns, every column contains exactly one blank. There are no constraints left on the coefficients. Conversely, if the support of a nonzero silent array consists of just one orbit, every column contains a blank, since every position is blank in some supported word. Thus equality in the product-of-factorials support bound occurs precisely for one signed orbit with one blank in each column.

**Strict gap.** If the number of canonical columns exceeds b, the support contains at least three orbits. Two would require a column full in the first orbit and a different one full in the second, because a given column cannot stay full in both. Those two columns would never be blank together, contradicting canonicity. More generally each nonzero tuple L forces at least one further tuple for each letter in each full column of L. Erasing it requires filling some other column to cancel the original term. The removed letter and the column that lost it distinguish all these other tuples.

For example, take three singleton columns, two blanks and one letter. Assign weights 1, 1, −2 to the three possible positions of the letter over the rationals. All erasure sums vanish, every two positions can be blank together and there are exactly three orbits. The factor three is sharp.

## 2. How an alternating action spreads

For a subgroup Γ of the permutations of I, call S a patch if it has at least three labels and Γ contains every 3-cycle on S fixing all other labels in I. A projected action on S alone is insufficient.

**Overlap lemma.** Two patches with even one common label generate the alternating group supported on their union. Conjugates of patches are patches. Thus any connected family of overlapping patches generates the alternating group on its union, for finite I.

**Proof.** At a common pivot o, write p(a,b) = (o a)(o b). The identity p(a,b)p(b,c) = p(a,c) gives the cross terms immediately if there is another common label distinct from the needed endpoints. Otherwise take a,b in the two exclusive parts. In the one-point overlap case choose v in the second patch distinct from o,b. A 3-cycle of the first patch sends o to a while fixing b,v. Conjugation supplies the alternating action on {a,b,v}. This triple meets the second patch in two points, giving the cross term. Pivot cycles generate all 3-cycles on the union.

For the thirteen-label application, start with the five flexible labels. For each exterior pair a supported repair yields a second patch meeting the first and containing an endpoint. An actual symmetry preserving the first patch and exchanging the two endpoints brings in the other. This works for any number of such pairs. If just one transposition is excluded, the generated containment Aₙ ≤ Γ gives Γ = Aₙ by index two. The existence of those repairs, symmetries and the excluded transposition is graph-specific.

**A separate lifting fact.** If a group maps onto a nonabelian simple group and finitely many normal subgroups each map onto it, their intersection does too. For two such subgroups, lift two noncommuting elements separately. The commutator lies in the intersection and has nonidentity image. Normality and simplicity finish the proof, followed by induction. In particular an action on fewer than k points can be killed while retaining a quotient Aₖ for k ≥ 5, since the image on those points has order less than k!/2.

## 3. Gluing lifts on overlapping supports

Let G act on a finite set Ω with distinguished label sort I, inducing a surjection π onto Aₙ. Write K for its kernel. Use left actions, so gh acts first by h. On a G-invariant part of Ω suppose every element v has an equivariant support S(v) ⊆ I of size at most d. This means S(gv) = π(g)S(v). The support of a label i is {i}. Multiple elements, even from different orbits, may have the same support. Write X(T) for the elements of this part supported **inside** T, including empty supports. Call the elements with support exactly S the fiber over S.

**Fixed-lift hypothesis.** Whenever |T| ≤ n − 5, every even label permutation fixing T pointwise has a lift fixing X(T) pointwise. Section 5 verifies this condition without a splitting assumption.

Two operations will be used repeatedly. If a lift g and an even permutation τ agree on T in their label actions, multiply g on the right by a lift of π(g)⁻¹τ fixing X(T). This changes its label action to τ and preserves its effect on X(T). In particular, if π(g) fixes T, we can replace g on X(T) by a member of K. Second, if u ∈ K fixes X(D) pointwise, then tut⁻¹ fixes X(π(t)D) pointwise. It still agrees with u on X(B) if t fixes X(B) pointwise, since u preserves that set.

**Lemma.** Choose integers 1 ≤ d ≤ q and z ≥ 0. Reserve a nested sequence of sets of labels with the following sizes. Set a = |Z₀|.

```math
Z_0\supseteq\cdots\supseteq Z_d,\quad |Z_d|=z,\qquad |Z_{k-1}\setminus Z_k|=q-k,\qquad a=z+dq-\frac{d(d+1)}2.
```

Assume n ≥ max(a + q + 2, a + 6). Let σ be a transposition outside Z₀. There is a bijection F on the supported part that induces σ on labels. For every L disjoint from the final anchor set with |L| ≤ q there is a lift g in G with

```math
\pi(g)|_{L\cup Z_d}=\sigma|_{L\cup Z_d},\qquad g|_{X(L\cup Z_d)}=F|_{X(L\cup Z_d)}.
```

**Proof by induction.** At stage k prescribe a bijection on every fiber with at most k labels outside Zₖ, mapping the fiber over S onto the fiber over σS. For every L ⊆ I ∖ Zₖ of size at most q require a witness g that agrees with σ on the labels in L ∪ Zₖ and realizes all prescribed maps for supports contained in L ∪ Zₖ. A map on a fiber outside the current stage is not required to persist.

At stage zero use identity on X(Z₀). Given L, extend the requested label action on L ∪ Z₀ to an even permutation by switching two unused labels if needed. The fixed-lift hypothesis supplies a witness.

For the step to k, put D = Zₖ₋₁ and Z = Zₖ. Retain all prescriptions currently needed which had fewer than k labels outside D. The only new prescriptions have an exact set A of k labels outside Z, all of them outside D. For each such A, choose one previous witness b for L = A and use b on every fiber with S ∖ Z = A. Its action on A ∪ D already agrees with σ. Choose b once per A, independently of all future tests L.

Fix a test L at stage k. Start with the old witness g for L ∖ D. It agrees with σ on L ∪ D and realizes the retained maps on X(L ∪ Z). For each new A ⊆ L we construct a correction relative to this **original** g. On A ∪ D the label action of g⁻¹b is trivial. Replace it on X(A ∪ D) by u ∈ K. Both witnesses realize the same previous maps on every fiber contained there with fewer than k labels outside D. Thus u fixes all those fibers pointwise.

Choose t fixing X(A ∪ Z) pointwise, fixing the labels A ∪ Z and taking the q − k labels of D ∖ Z onto a set covering L ∖ A. This is possible since |L ∖ A| ≤ q − k. Extend the partial label bijection evenly using two spare labels, then use the fixed-lift hypothesis. For all replacements and transports here the largest set to be fixed has size

```math
k+|Z_{k-1}|\le a+1\le n-5.
```

The bound follows since the left side starts at a + 1 and successive differences are 1 − (q − k) for k < d. The correction tut⁻¹ agrees with u on X(A ∪ Z). For any other required fiber inside L ∪ Z its support misses a member of A. Its preimage under t is inside A ∪ D and still misses that member, so the correction fixes this fiber pointwise. This includes fibers involving labels released from D at this stage.

Right-multiply g by all the corrections. Each preserves supports and fixes all other required fibers, so their order does not matter on the tested fibers. The resulting witness works for L. At stage d every support is covered. The maps fit to a bijection because they are bijections on fibers and σ permutes the support sets. The witnesses force the prescribed label action. This proves the lemma.

**Immediate application to arity r.** If every support has size at most d, use q = rd and z = 0. Every tuple of at most r elements has its supports inside some L of size at most q. F agrees on the entire tuple with a member of G. It therefore preserves every G-invariant relation of arity at most r in both directions. This argument never chooses a homomorphic section of π.

### A direct generalization of the triple lemma

**Block theorem.** Let r ≥ 2 and n ≥ max(2r + 1, r + 5). Partition a finite relational structure of arity at most r into n nonempty blocks, each with at most n − 2 elements. If every even permutation of the blocks extends to an automorphism, every permutation extends. Unary colors may be arbitrary. For graphs the range begins at n = 7. In particular thirteen triples can be replaced by thirteen blocks of up to eleven elements in this elementary argument.

**Proof.** Add the labels as a separate sort and the binary block membership relation. Work in the preimage of Aₙ and support every original vertex by its block label. The group over the stabilizer of label i maps onto the simple group Aₙ₋₁. Its action on block i has image of order at most (n − 2)!, strictly smaller than the order of Aₙ₋₁. Thus the kernel of this action still induces Aₙ₋₁. Given T containing i and at most n − 5 labels, restrict to the preimage of the pointwise label stabilizer of T. The subgroup fixing block i pointwise is normal there and still surjects onto the alternating group on the remaining labels. Intersect these subgroups for i in T using Section 2. This proves the fixed-lift hypothesis. Use d = 1, q = r, z = 0 in Section 3. The resulting odd automorphism together with the even ones gives every permutation.

The same argument allows any number of distinguished families of blocks indexed by the same labels, provided the individual restrictions have small enough image and the action on the families is coordinated. One applies the intersection argument separately to each restriction. The resulting bound concerns each restriction, even if their product is large.

The arity restriction matters. On n singleton blocks, declare a tuple of n − 1 distinct labels to be in a relation if completing it with its missing label gives an even ordering relative to a fixed reference order. Every even permutation preserves this relation. Every odd permutation reverses it. This example makes no assertion about optimal intermediate arities.

## 4. A smaller budget for binary relations

For n ≥ 13 take d = q = 3 and z = 4. The anchor sizes are 7, 5, 4, 4. The lemma requires exactly n ≥ 13 with these choices. Write Z for the final four labels. A single support has a witness. A pair of supports A,B also has a common witness when its union uses at most three labels outside Z.

Otherwise put P = A ∖ Z and Q = B ∖ Z, interchanging the roles so |Q| ≥ |P|. Now |Q| ≥ 2. Take witnesses g for P and h for Q. Adjust g without changing it on X(P ∪ Z) so its label action agrees with σ on P ∪ Q ∪ Z. This union has size at most ten. On X(Q ∪ Z) replace g⁻¹h by u ∈ K. The two witnesses realize F on their common domain, so u fixes

```math
X\big((P\cap Q)\cup Z\big)
```

pointwise. To keep the correction on B and protect A, choose t fixing B label by label and X(B) pointwise such that the preimage of A under its label action lies inside (P ∩ Q) ∪ Z. Every member of A ∩ B is already there. To cover A ∖ B, use distinct labels in Z ∖ B. There are at least three of them because |Q| ≥ 2 and |B| ≤ 3. Complete the partial permutation evenly and apply the fixed-lift hypothesis on B.

Now tut⁻¹ fixes X(A) and agrees with u on X(B). Consequently gtut⁻¹ matches F on both fibers. This proves binary preservation for all supports of size at most three, with arbitrary multiplicity and arbitrary kernel action within the fibers.

## 5. Why small orbits cannot distinguish parity

Let G be the full automorphism group, with π(G) = Aₙ on the distinguished labels. Suppose for contradiction that every orbit has size less than M = 2 $\binom{n}{4}$. This also holds for the labels. For v in an orbit Δ, let H be the image of its stabilizer. Then

```math
[A_n:H]\ \le\ |\Delta|\ <\ M\ <\ \binom n6\qquad(n\ge13).
```

The last inequality follows from (n − 4)(n − 5) > 60. We use the small-index theorem of Dixon and Mortimer, *Permutation Groups*, Theorem 5.2A, in the form of [Kielak, chapter V, Theorem 3.8, pp. 86–87](https://people.maths.ox.ac.uk/kielak/habilitation.pdf#page=90). At r = 6, apart from the balanced bipartition case treated below, H contains all even permutations fixing some set of at most five labels pointwise. The exceptional low degrees do not occur.

**Unique support.** Choose the least such set S. It exists because if two sets work, their complements overlap in at least n − 10 ≥ 3 labels. The overlap lemma shows their intersection works. Conjugation gives equivariance of the least set. If H = Aₙ the support is empty. The least support of a label is its singleton.

Within each orbit Δ all supports have a common size s. Transitivity of Aₙ on the s-subsets implies that every such support occurs and the fibers have equal size. For s = 4 or 5 there is exactly one element in Δ for each support, since |Δ| < 2 $\binom{n}{4}$. We reserve these orbits for the end.

**The balanced exception.** For n = 2m ≥ 14 the other possible index is half the central binomial coefficient. It exceeds M from n = 16 onward. At 16 the two numbers are 6,435 and 3,640, and their ratio increases with each increment by two, by the factorial formulas. At n = 14 the index is 1,716 and M = 2,002. The subgroup contains the alternating groups on both halves. If an element mixed a half across both halves, the conjugate patch would meet both and generate all of A₁₄. Thus H preserves the bipartition and by index is its full stabilizer in A₁₄. Since the index divides |Δ|, that orbit has size exactly 1,716. The natural equivariant map to unordered bipartitions is bijective. Reserve this orbit as well.

**Pointwise lifts.** Consider the remaining orbits, with s ≤ 3. In one orbit take its fiber Y over S and restrict G to the preimage of the label group fixing S pointwise. This subgroup preserves Y and projects onto Aₙ₋ₛ. Every individual point stabilizer in Y still projects onto all of Aₙ₋ₛ by the support condition. We need to fix the entire fiber simultaneously.

Apply [Babai, Graph Isomorphism in Quasipolynomial Time, Theorem 8.3.5](https://arxiv.org/pdf/1512.03547#page=62) to the permutation image on the disjoint union of Y and a copy of the n − s remaining labels. The copy ensures the quotient is still defined on that image. In the form used here, a group inducing Aₖ can fix all points whose stabilizers still induce Aₖ simultaneously if k > 8 and its largest orbit has length less than 2 to the power k − 2. Here k = n − s ≥ 10 and

```math
|Y|<\frac{2\binom n4}{\binom ns}<2^{\,n-s-2}\qquad(0\le s\le3).
```

At n = 13 the four intermediate bounds are 1,430, 110, 55/3 and 5. Each grows by a factor (n + 1 − s)/(n − 3) < 2 at the next n. The label orbit itself also satisfies the inequality. Babai's theorem therefore gives surjectivity after fixing Y pointwise.

For any T containing S with |T| ≤ n − 5, further restrict the desired label actions to the pointwise stabilizer of T. Every such action still has a lift fixing Y. The subgroup fixing Y pointwise is normal inside the preimage of that label stabilizer, since the fiber within the chosen orbit is preserved setwise. Intersect these subgroups for all fibers supported inside T, separately over every orbit. Section 2 applies with the common nonabelian simple target $A_{n-|T|}$. This proves the fixed-lift hypothesis of Section 3 on the entire remaining part. No bound on the number of orbits is used.

**Reassembling the structure.** Use Section 4 to obtain F on supports of size at most three. On each reserved orbit apply σ to the indexing subsets or unordered bipartitions. To compare a pair with one small support A and a reserved index, start with a witness on X(A). Choose an even label action agreeing with σ on A and carrying the reserved index to its σ-image. For a subset, switch two labels outside its union with A to correct parity. For a bipartition, use two labels in the same half outside A. Adjust the witness by the fixed-lift property on A.

For two reserved subsets there are at least three labels outside their union. For a subset and a bipartition, two labels outside the subset lie in the same half. For two bipartitions, two labels belong to the same cell of their common refinement, which has at most four cells. In each case a transposition stabilizes both indices, so an even action realizes the desired two images. Each reserved orbit has just one element per index.

We have a bijection agreeing on each ordered pair, including repeated entries, with a member of G. It preserves all unary and binary relations and their complements. Hence it is an automorphism, yet it induces the odd permutation σ. This contradiction proves the proposed orbit bound.

## 6. Two consequences

**The matching case.** Assume the [reduction to thirteen labels](https://github.com/LocalSymmetry/gnomon-public/blob/73c870ca4121b0b977d78cb7a764281ef6fe948a/preprints/movable-isolates/Thirteen.md) from the earlier working draft. Its hypotheses include nonisomorphic parents with equal edge decks after common isolates are removed, minimum degree three, and a single nontrivial component in the graph induced on degrees three and four. That component is a path on four vertices R with one extra leaf at each vertex. There is exactly one isolated vertex of full degree three in the induced graph. The four leaves and that isolate form F₀. Outside R ∪ F₀, two vertices of internal degree four must be adjacent for this branch to apply.

The earlier reduction gives eight matched ends together with F₀ as a label sort U of size thirteen. On forgetting R and the matching edges, keep U and W distinguished, the graph on W and all remaining incidences. Its full induced group on U is A₁₃. The thirteen neighborhoods in W are disjoint triples. Their union is invariant and has only 39 vertices. The orbit of size at least 1,430 must therefore lie wholly among the other vertices B in W. Thus

```math
|V|=4+13+39+|B|\ \ge\ 56+2\binom{13}4=1{,}486.
```

The surviving obstruction must include at least one large transitive orbit of the reduced structure. This conclusion alone neither excludes such an orbit nor constructs a pair of equal-deck parents. The next test is to apply the remaining deletion equations inside that orbit.

**Fixed arity.** For any fixed r ≥ 2 and all sufficiently large n, set

```math
d=\left\lfloor\sqrt{n/(4r)}\right\rfloor,\qquad q=rd,\qquad z=0.
```

If a finite relational structure of arity at most r induces exactly Aₙ on a distinguished sort, some orbit has size at least $\binom{n}{d+1}$. Indeed, assuming all orbits smaller, use Dixon–Mortimer with parameter d + 1. This threshold is at most n to the power d + 1, hence is 2 to the power o(n). The balanced index is at least 2ⁿ divided by 2(n + 1), so the exception disappears. All supports have size at most d and the same pointwise-lift argument works since n − d grows linearly and the orbit threshold is subexponential. Now a ≤ rd² ≤ n/4 and q grows as the square root of n for fixed r, so Section 3 applies and gives an odd automorphism. The claimed lower bound grows faster than every polynomial, since

```math
\binom n{d+1}\ \ge\ \left(\frac n{d+1}\right)^{d+1}.
```

The distinguished sort can also encode a family of blocks. Add one label per block and the binary membership relation, preserving the sorts. In the thirteen-label reduction the incidence graph already provides these labels. The assertion concerns the full automorphism group of the stated relational structure. A proper subgroup acting by even permutations inside a larger automorphism group does not meet its hypothesis.

**Relation to earlier bounds.** Liebeck's theorem as quoted in [On the Power of Symmetric Linear Programs, Lemma 9](https://www.cs.upc.edu/~atserias/papers/symmetric-lps/symmetric-lps.pdf#page=21) gives an exponential order bound for graphs whose entire automorphism group is isomorphic to an alternating group of degree greater than 22. Here the specified permutation action can have a nontrivial kernel. The argument bounds the size of a single orbit in that setting. No claim of priority is made.
