# Edge reconstruction at cycle rank three
## A proof candidate for connected tricyclic graphs

**Claim.** Let G be a connected finite simple undirected graph with |E(G)| = |V(G)| + 2. If a finite simple graph H has the same multiset of unlabelled single-edge deletions as G, retaining all vertices in every card, then H is isomorphic to G.

Each edge contributes one card, including duplicate isomorphism types. H is unrestricted. The argument combines a structural proof for arbitrary attached trees with a finite, reproducible check for the small boundary cases. LocalSymmetry / Gnomon developed this AI-assisted candidate. Lean checks selected lemmas. The full theorem awaits formal verification and independent human review. We make no priority claim.

## Why two successive deletions help
A leaf card shows the core and almost all of its decoration. If a rival is genuinely different, the only way to explain the card is to exchange a rooted tree T with one of its one-leaf predecessors S. That forces S itself to be present in the original graph. Truncate this copy of S to R. Two descriptions of the same rival now force one automorphism of the core to move three specified positions on a single cycle.

At cycle rank three the sum of excess degrees in the core is four. There are at most four branch vertices. This converts a question about trees of unbounded size into a short list of symmetry actions. When the action alone does not decide the placement, we delete a carefully chosen segment of the core and recognize its endpoints in the resulting subgraph.

## Proof map

* **Sections 1–2.** Recover the core, the orbit inventories and the contribution of selections containing every attached edge.
* **Sections 3–6b.** If any one rooted tree has at least two edges, the three-position argument applies. Its height may be one.
* **Sections 7–8.** If all nontrivial trees are single edges and there are at least three, use the symmetries of the shorter description by marked vertices.
* **Sections 9–10.** Handle zero, one or two direct leaves. The finite check is included in exact.py and uses only Python’s standard library.

The unrestricted edge reconstruction conjecture remains open in this analysis. Cycle rank means the dimension of the cycle space. It does not prescribe the number of simple cycles.

---

# 1   From the deck to the rooted trees
**Basic data.** Write n and m for the numbers of vertices and edges. Here m = n + 2. Some card is connected, by deleting an edge of a cycle. Hence H is connected too. For an isolate-free test F with s < m edges, the number of edge subsets inducing F after unused isolates are dropped is the sum of the corresponding counts over cards divided by m − s. Every such subset is counted once for each edge it avoids. All counts below count subsets, without embedding factors.

The degree counts are also known. If nᵢ vertices have degree i and Dᵢ is the total number of degree-i vertices across all cards, then

> Dᵢ = (m − i)nᵢ + (i + 1)nᵢ₊₁.

Start at i = n − 1 and descend. Every denominator m − i is positive.

**Common core.** Repeatedly removing vertices of degree at most one gives the 2-core C. It is connected, has minimum degree two or greater, and still has cycle rank three. Each component outside it is a tree attached by just one edge, since a cycle or a second attachment would enlarge the core. At each i in C combine all such branches into one tree Xᵢ rooted at i. The trivial tree is allowed. A marked root has a nontrivial tree. Write N = m − |E(C)| for the total number of tree edges, and Γ = Aut(C).

When a leaf exists, a card with an isolate fixes C. In both graphs its restoration joins the isolate as a leaf to the connected remainder and leaves the 2-core unchanged. Two decorations of C give isomorphic graphs exactly when Γ carries one list of rooted tree types to the other. The leafless case will use no supplied core.

**Selections with the entire core.** Select h < N outer edges and all of C. The resulting edge graph has 2-core C, even if some selected pieces are detached from their roots. Every copy in either host must use the whole core, since its 2-core lies in the host core and already uses all its edges. Thus we know all such selections by type, including the positions on C up to Γ.

**Orbit inventory for N ≥ 2.** First suppose N ≥ 3. A two-edge selection at two distinct roots detects whether more than one root is marked. If so, each tree has size less than N, measured in edges. For each orbit of roots count selections of a single nontrivial rooted subtree U there. Descend by size. Larger trees make a known contribution, and at equal size a tree contributes once exactly when its type is U. This gives the full multiset of Xᵢ in each orbit. Trivial trees fill unused positions.

---

# 2   What survives a cut
**One occupied root.** A single outer edge attached to C locates the orbit of the root. Its N-edge tree is determined by counts of all proper connected rooted subtrees. Indeed the one-edge count is its root degree for N ≥ 2. If that degree is at least two, each individual child branch including the root edge has size below N. Patterns of root degree one lie in one branch, so descending subtraction recovers their multiset of complete branches. If the degree is one, prepend the initial edge to each proper rooted pattern in the child tree to read its count. Induct on size, with the unique trees of sizes zero and one as bases.

For N = 2, a path rooted at an end gives one leaf, while two direct edges give two. The one-edge counts give the root orbits with multiplicities in the latter case. If both edges go to the same orbit, coincidence versus separation at vertices of common core degree d adds 2d + 1 versus 2d to the core’s number of adjacent edge pairs. This supplies the missing distinction. The orbit inventory now holds for all N ≥ 2.

**Full outer contribution.** For any proper test F we can count just those occurrences using all N outer edges. For each h < N take every full-core selection type from Section 1 with h outer edges. In a representative count the subsets of its canonical core which, with exactly its selected outer edges, yield F. Multiply by the number of such selections. Each occurrence using fewer than N outer edges is counted exactly once, by adjoining all omitted core edges. Subtract this total from the full count of F.

**Peeling rule.** Let H₀ be the maximum height of any tree from its root. Retain all outer edges and a proper core subset J meeting every marked root. Ignore unused isolates. Suppose H₀ rounds of simultaneously deleting vertices of current degree at most one remove precisely the N outer vertices. This test transfers as a decorated copy of J. Indeed in a copy counted by the full outer contribution all N true outer vertices are present and must peel within H₀ rounds, even if a root lost core edges. The number removed is exactly N by isomorphism. Hence no present core vertex has disappeared. The remaining graph and the rooted attachments on it are intrinsically identified.

This hypothesis holds if every retained vertex of J has degree at least two in J. It also holds when every vertex of lower degree has degree one and carries a tree of height H₀. Through the start of the last round each such vertex keeps a child and a core neighbour. This argument is simultaneous, so it also applies to two tips.

---

# 3   Two views of one rival
Assume some rooted tree has at least two edges. Choose T of maximum height and, among ties, maximum size t. Thus t ≥ 2 even if every tree is a star. Write X for the original decoration and suppose it admits an inequivalent rival. Deleting a leaf edge of T at v leaves an isolate and replaces T by a rooted predecessor S.

**Alignment.** Match this card in the rival. A card isomorphism identifies the cores. The inventories force the same change of types, losing T and gaining S in that very orbit. Restoring at v would reproduce X. Therefore the rival has a description Y obtained by swapping v and some w where X has S. This works for every leaf truncation of every nontrivial type. In particular no fixed point of Γ can be marked.

Now truncate the actual S at w in X to R. Again the same rival is described, this time by exchanging w with u where X has R. Call this description Z. The sizes t, t − 1, t − 2 are different, so all three positions are distinct.

| Position | Original X | First alignment Y | Second alignment Z |
|---|---|---|---|
| v | T | S | T |
| w | S | T | R |
| u | R | R | S |

**One long cycle.** Some g in Γ carries Y to Z. Each cycle of g balances its own multiset of types. No nonempty proper subset of the three rows balances, so one cycle contains v, u and w. They occur in that order. From v the value S persists through unchanged rows until it arrives at u, then R persists to w, and T returns to v. On every other cycle g preserves X. In particular N ≥ 3, since t + (t − 1) ≥ 3.

**A restriction outside the orbit O of v.** On any other Γ-orbit D the decoration X is g-invariant. If D has a mark, truncate there and align as above. The resulting rival differs on D by swapping two unequal labels, yet must be Γ-equivalent to Y, which agrees with X on D. Thus a nonempty proper g-invariant color class in D can lose one point and gain one other point within its Γ-orbit of subsets. Ruling out such an exchange rules out all marks on D.

The first alignment swaps two nontrivial types. Its set of marked vertices is therefore exactly that of X. This observation will keep single occupied blocks identifiable.

---

# 4   The small branch actions
**Four positions.** Suppose the special cycle has length four, its opposite pairs belong to a Γ-invariant matching, and each opposite pair can be exchanged while fixing the other and preserving all X labels off the cycle. Insert the fourth point d into the order v, u, w. If d follows w or u, the opposite exchange realizes Y or Z respectively. If d follows v the cyclic word in X is T,S,R,S. The two pairs change from (T,R),(S,S) to (S,R),(S,T) in Y. Count selections of rooted T and S at matched points with all the core. Since N ≥ 4t − 4 > 2t − 1 the count is proper. By sizes the changed pairs contribute zero versus one. Every other pair is unchanged. This contradiction disposes of all three orders.

**Independent blocks.** Suppose disjoint blocks in a class are freely interchangeable with independent internal symmetries, all extendible fixing the other classes. If every block has weight less than N, its full decoration multiset is determined. Count every nonempty rooted pattern supported in one block, by block type up to these symmetries. A selected pattern identifies its block uniquely. Subtract larger weights first as in Section 1. The premise holds for both X and Y since support agrees. If one block carries all weight and its internal action has exponent at most two, then v and w are in that block, as both are marked. The description Z still marks v, and has only one occupied block, so u is there too. Now g must stabilize the block, contradicting its long cycle.

**Kernel.** Suppress maximal degree-two threads, permitting loops and parallel edges. The branch excess sum is four. Branch degree lists are (6), (5,3), (4,4), (4,3,3) or (3,3,3,3). Automorphisms are exactly branch permutations preserving length multisets for each endpoint pair, lifted with arbitrary equal-thread permutations and independent loop reversals. If the branch action is trivial, marked branches are impossible. Equal threads at fixed endpoints give independent blocks as above. A single thread permits at most reversal.

For two moving branches the only cases are four parallels or two parallels with a loop at each end. With three branches only the two cubic branches can interchange. A triple bundle disconnects them or precludes their exchange. In a cubic kernel one loop fixes its branch and neighbour. Two looped vertices attach to different other vertices, allowing at most simultaneous exchange. Three loops give a fixed centre with three arms, each a spoke ending at a looped branch. Group arms by spoke and loop lengths. The independent-block argument applies. With no loops a double edge forces an opposite double edge, joined by a single matching. Its branch group lies in the Klein four preserving both matchings. The remaining simple kernel is K₄.

---

# 5   Where the cut can be restored
**Finishing the small actions.** Set aside K₄ and the four parallel threads. In the remaining cases of Section 4 with moving branches, after handling the claw, every branch permutation squares to the identity. Each loop is unique at its branch, and every bundle of parallel threads has size at most two. Thus g² can only reverse loops or interchange equal parallel threads. If g stabilizes a loop or bundle setwise, it squares to the identity there, because end reversal commutes with a two-thread permutation.

A long cycle must therefore have length four and alternate between two distinct loops or two distinct bundles. Its opposite pairs are the pairs of g². Apply the action of g² on either physical loop or bundle independently. This preserves all other labels there since g preserves X on the other cycles. The matching pairs symmetric loop positions or corresponding points of equal parallel mates measured from the same end. These pairs form an invariant matching, omitting fixed midpoints. Section 4 gives the contradiction.

**Two cuts for the remaining kernels.** A whole cut removes an internally bare thread. A prefix cut removes the segment from a branch A to an interior mark x of maximum height, with the open segment unmarked. Every discarded interior vertex is bare. In a whole cut the retained minimum degree is at least two. In a prefix the only tip is x. Both tests therefore transfer with all their decorations by Section 2. The number of edges removed is known by subtraction.

For four parallel threads the two poles still have degree at least three and exhaust all branches. Degree deficiencies locate the missing endpoints, either both poles or one pole and x. All outside vertices are bare and of degree two. The missing edges form the single required path, as any surplus cycle would be disconnected. The isomorphism extends along this path.

**A prefix in K₄.** Three branches are visible. The fourth cannot be outside the image. Otherwise the unused graph has one trivalent branch and one terminal x, forcing a loop thread at that branch. If x itself is the hidden branch, the two unused incidences there likewise force a loop. Thus the missing path runs from x to a degree-two point of the retained graph.

Call the first visible branch from x B, and the other two P and Q. The hidden branch cannot lie on x–B, which would make a loop. Nor can it lie on B–P or B–Q, which would create parallel threads to B. It must split one of the two P–Q paths avoiding B. With uniform thread lengths the doubled path identifies the hidden midpoint. Once matched, the missing path extends the isomorphism.

---

# 6a   The exceptional actions
**A whole cut in K₄.** The remaining graph is a theta, three internally disjoint paths between P and Q. Both missing branches must be degree-two points in the theta. If both were outside, there would be no unused incidence on the image. If only one were outside, the one terminal and one outside trivalent vertex would force a loop. The missing path joins points on different theta paths, as two points on the same path would already be joined by a thread. Uniform lengths identify the two doubled paths and their midpoints. In all cases one may first exchange equal paths with identical decorations read in the same direction.

**Four parallel threads.** Return to the long cycle from Section 3. If g fixes the poles it visits at least three threads at a common coordinate. All other coordinates along them agree by invariance off the cycle. Swapping the threads at v and w realizes Y. If g exchanges poles it must permute threads by a 3-cycle or 4-cycle, since length-one and length-two cycles of threads only give position cycles of length at most two.

Consider a nonmiddle interior orbit D other than O. Each thread in its length class contributes two points at equal distance from opposite ends. For a 3-cycle, the six points on the cycled threads form one g-cycle and the fixed thread’s two points exchange. An invariant subset is a union of full pairs, a property lost by one exchange. For a 4-cycle each of the two g-cycles selects one point per thread and two near each pole. Changing threads violates the first balance and staying on the same thread violates the second. Section 3 excludes any mark in D.

The pole orbit is too small for the long cycle, so v is interior. Along its thread only a midpoint or the position symmetric to v could obstruct access. From the nearer end neither intervenes. If v is the midpoint all other interior positions on that thread are bare. A prefix works.

**K₄ with uniform threads.** Its faithful branch action forces g to be a 3-cycle or 4-cycle. Each interior orbit is the six unordered edges for midpoints or the twelve directed edges for a fixed distance from the nearer end. Under a 4-cycle every invariant subset has constant degree, or constant in- and out-degrees. Replacing one edge or arc while maintaining these constants forces both original endpoints. Thus every such orbit outside O is bare.

For a 3-cycle on branches, the unordered edges split into the triangle on the moving branches and the star at the fixed one. Two distinct triangles, or two distinct stars, share at most one edge. The directed version needs one more check.

---

# 6b   Symmetry and unequal lengths
**Directed edges under a 3-cycle.** The four g-cycles are the two directed rim triangles and the inward and outward stars. Up to complementation a proper nonempty invariant set consists of one or two triples. A directed triangle or one-way star is determined within its orbit by two arcs. A bidirected triangle or star cannot change a single arc and remain bidirected.

For a rim triangle plus a one-way star, the out-degree list is (3,1,1,1) or (0,2,2,2). A one-arc replacement changes each entry by at most one, so it cannot move the exceptional centre. All star arcs are forced, and two triangle arcs fix the third. By Section 3 all other interior orbits are bare. If v is a branch use a whole cut. Otherwise only its own interior orbit may carry marks, and the prefix from the nearer end works.

**Unequal spokes and rim.** A 3-cycle forces the three spokes at the fixed hub to have common length a and the rim threads length b. If a differs from b the group is the full symmetric group on the rim. The hub is bare. Outside O each nonfixed orbit is one transitive g-cycle except for the two directed rim orientations in a nonmiddle rim orbit. A constant nontrivial type contradicts the predecessor condition. The two orientations cannot differ by one exchange. All these other orbits are bare.

If O lies on spokes, every permutation of its three points is realized and swapping v,w is possible. Otherwise omit a bare spoke. The remaining theta has lengths b, 2a, 2b. The omitted length a identifies a spoke in every completion. The hidden hub and rim branch split the latter two paths at their midpoints. Only b = 2a creates a tie. The hub and spoke interiors are bare in both hosts. If the two choices occur, both candidate hub paths have bare interiors and can be exchanged.

**Unequal square and diagonals.** A 4-cycle gives square length a and diagonal length c. When unequal the group is dihedral of order eight. All orbits except the directed sides at a fixed offset are transitive under the quarter turn. The two directed square orientations cannot change one arc and stay regular. Hence all orbits outside O are bare. Nonmiddle diagonal points in O would form the four corners by their nearer ends. Reflections exchange either opposite pair while fixing the other pair, invoking Section 4. The two diagonal midpoints cannot support a long cycle. Thus the diagonals are internally bare. Omit one. The paths have lengths c, 2a, 2a. The two split points are midpoints. When c = 2a competing direct paths are bare and interchangeable. This closes the multi-edge tree case.

---

# 7   Three or more single leaves
Now let each marked root carry just one edge, with k = N ≥ 3. The inventory ensures the rival has the same form. All selections of fewer than k marks are known up to Γ with multiplicities. Section 2 applies with height one.

**Compression.** If two marked interiors occur on a thread, remove the interval between consecutive ones, in linear order even for a loop. This transfers with all marks. Every branch retains full degree, hence maps to a branch. The branch degree sum forces equality of all these degrees in the image. Only the two marked tips lack incidences, and the intervening bare path is uniquely restored. We may assume at most one interior mark per thread in either graph.

Group positions into slots under automorphisms fixing every branch. A branch is one slot. For each bundle at a given endpoint pair and length, use a slot per position measured from a fixed end, identifying reflected positions on loops. The vector S of slot mark counts determines the decoration up to this subgroup. Indeed the positions counted on distinct threads can be matched by permuting the equal threads and reversing individual loops. It remains to identify S up to the induced branch group D.

Every D-invariant polynomial of degree below k in S is known. Substitute the sums of binary mark indicators for S. Reduce powers of each indicator to that indicator. A sum of monomials over a Γ-orbit of subsets is exactly the count of selections in that orbit, and all monomials now have degree below k.

**The claw.** The three arms ending in loops may be grouped by their spoke and loop lengths. Their centre is fixed. If no arm carries all weight, descending block counts recover their multiset in each class as in Section 4. This premise is decidable by the centre mark and the two-mark selection count across different arms. If only one arm holds all marks, single-position counts recover its type and contents, since there is at most one loop-interior mark. Permuting arms within a class completes the match.

**Small groups.** Outside the claw, K₄ and four parallels, the branch group is trivial, of order two, or the regular Klein four on the cubic kernel with opposite doubled edges. Decompose S into its character components by averaging gS over D with signs given by each character. These components sum to S by sign orthogonality. The trivial component is known. The outer product of each other component with itself is a quadratic invariant and determines it up to sign. Any sign on one nontrivial character, or on two different ones in the Klein four, is realized by translation.

---

# 8   Completing the binary case
**The third sign.** If all three nontrivial components occur, the product of a nonzero coordinate from each is invariant and fixes the product of signs when k ≥ 4. This is the only constraint. At k = 3 a residual ambiguity, up to translation, negates all nontrivial components. On a slot orbit of size d and total s it sends each entry x to 2s/d − x.

An occupied four-slot orbit of odd total is then impossible by integrality. At total two, concentration gives a negative entry. A split pair is fixed by translation by its difference and contributes at most one nontrivial character. The remaining unit can supply at most one more. Without occupied four-slot orbits, only midpoint slots remain. Indeed a fixed nearer end would fix a branch in the regular action. A midpoint on endpoints z and z + h has stabilizer {0,h}, including pooled parallel midpoints. The two matchings use just two differences h, hence at most two nontrivial characters. This removes the last ambiguity.

**Four parallels.** A marked interior admits a prefix cut. Without one, a whole cut works by Section 5.

**Binary K₄.** If only branches carry marks, omit a thread between two marked branches. The only marked degree-two vertices of the theta are the hidden branches in either completion. Otherwise choose an internally marked AB with bare opposite PQ if possible. If none exists, take a shortest internally marked PQ and cut its necessarily marked opposite AB.

Set u = AP, v = AQ, y = BP, z = BQ and d = PQ for thread lengths. Orient AB so y differs from z or u = v, reversing A and B if needed. Cut from A to the first interior mark x. The visible chain from x to B and the omitted length fix AB. The visible lengths y,z leave the multiset {u,v,d}. The P–Q paths have lengths d and u + v. The latter exceeds both summands, so which path is direct is forced unless d = u + v. The split is oriented too. Swapping u,v changes the remaining incident triples at P,Q from {y,d,u},{z,d,v} to {y,d,v},{z,d,u}. The triples at A,B are unchanged. Equality therefore requires u = v or y = z.

In the tie, the inventory fixes the number of interior marks on length-d threads. Subtract the unchanged contributions on AB, BP, BQ. The competing paths must have equally many interior marks. If the direct one was bare, both are bare. Otherwise the shorter split threads are bare in both hosts by minimality. Each path in its split role can be marked only at offset u from P. Their marks thus agree in order. Exchange the paths fixing P,Q and extend across the omitted prefix.

---

# 9   A finite boundary
**No leaves.** The rival also has minimum degree at least two. If two degree-two vertices are adjacent, deleting their edge gives a card with two leaves. The only restoration is to join them. Thus in an unresolved pair every thread in each graph has length at most two. The certificate compares all such leafless graphs of the same order, including across different kernels.

**One or two direct leaves.** These cases do not require an assumed core. Match an isolate card as in Section 1. With two leaves, restoring onto the surviving leaf would leave only one leaf. Thus every rival has exactly the same number of direct leaves on the same abstract core. In particular no leaf has a degree-two neighbour.

If four distinct degree-two vertices occur consecutively, delete the middle edge. The two new leaves are exactly the leaves with degree-two neighbours. To restore the leaf count we must join two leaves. Neither degree-two neighbour can change degree. Consequently both new leaves must be chosen. This works on either side of a putative tie, even when the edge is a bridge. In the remaining graphs a thread may contain at most three consecutive unmarked interior vertices.

**Finite generation.** With b branches there are b + 2 threads and 1 ≤ b ≤ 4. Enumerate all multisets of b + 2 unordered endpoint pairs, including loops, retaining connected kernels of minimum degree at least three, up to branch permutations. There are 1, 4, 5 and 5 kernels for the four respective values of b.

A thread of length L with j distinct interior marks satisfies L ≤ 4(j + 1). Thus the sum of floor((L − 1)/4) over threads is at most two. Enumerate exactly the lengths within this budget, subject to loops having length at least three and at most one length-one thread per nonloop endpoint pair. Sort equal-end bundles and take the least length tuple under kernel relabelling. In particular there are at most 32 vertices after adding the leaves.

Enumerate one or two root positions with repetition. A thread with at least four interior vertices must be hit. With one mark on its interior list of size a the zero-based index i satisfies a − 4 ≤ i ≤ 3. With two indices i ≤ j the maximum of i, j − i − 1 and a − 1 − j is at most three. These conditions include coincidence. They are exactly the gap tests implemented in placements. Take one representative per orbit under length-preserving branch permutations, adjacent equal-thread transpositions and loop reversals. Every core automorphism is generated this way by Section 4.

---

# 10   Separating the finite cases
**One leaf.** The number of adjacent edge pairs increases over C by the core degree of the root. Compare roots of equal degree. The number of paths of length d starting at the root in C is the excess over C of the number of unoriented paths of length d + 1 in the expansion. The leaf endpoint fixes the direction.

**Two leaves.** The isolate cards give the unordered pair of surviving root orbits, and Section 2 distinguishes coincidence. For a fixed pair of orbits compare the number of simple paths of each length d between the two roots. This is the number of paths of length d + 2 using both leaf edges. Obtain it by subtracting the two one-leaf counts from the two-leaf count and adding back the bare core count, all at length d + 2. A coincident pair has one path of length zero at its root. Every path used is proper, since a simple path has at most n − 1 edges.

**Exact comparison.** For each remaining pair compare an invariant of the actual decks. On each card start with vertex degrees. Twice replace each color by the ordered pair of its old color and the sorted tuple of old neighbour colors. Sort all vertex colors, then sort these tuples over the cards. Isomorphic decks agree at every step. The comparison uses exact nested tuples. It never concludes isomorphism from a tie.

| Family | Representatives | Pairs after initial tests | Pairs after paths |
|---|---|---|---|
| Leafless | 28 | Across cores by order | Direct card test |
| One leaf | 58,846 | 96,782 | 0 |
| Two leaves | 908,086 | 27,376 | 10 |

All ten remaining pairs separate, as do the leafless cases. The script records 74,290 core length orbits across its whole generation envelope. It exhausts the finite cases of Section 9, completing the proposed proof.

**Reproduction.** Run python exact.py in a writable directory with Python 3.10 or later, with assertions enabled. The script needs no packages or network access. Check for fifteen kernel rows, the totals above and an empty unresolved list in exact.json. The ten ties before the final test are recorded there by kernel, lengths, placements and path counts.

**Trust boundary.** The last step relies on the implementation and its execution. The independent counts and the tree witness provide additional checks. The reduction to these cases and the computation remain outside Lean.

**Related work.** Bondy, On Ulam’s conjecture for separable graphs (1969), studies limbs under vertex deletion. Manvel and Weinstein, Nearly acyclic graphs are reconstructible (1978), treat a related vertex problem. Neither result is assumed in the proof.

---

# Appendix   The last ten pairs
All ten ties left by the simple path comparison have a second, short distinguishing test. This test gives a way to check the final two-leaf cases without implementing color refinement.

**Shape of a tie.** In every record of path_ties in exact.json the two distinct marked roots u,v are nonadjacent and have just one common core neighbour c. In one candidate c has degree two. In the other c has degree three or four. The independent reader trees.py rebuilds the lists of neighbours directly from the thread endpoints and lengths and checks these statements on every row.

**The witness.** Take a tree with one trivalent centre and three arms of lengths 2, 2 and 1. Let s(X) count edge subsets of X with exactly this shape after dropping unused isolates. These counts are available since five is less than the host edge count. Write Cᵤ and Cᵥ for the expansions with just the indicated root marked. Both types are known from the isolate cards, so the deck determines

> s(G) − s(Cᵤ) − s(Cᵥ) + s(C).

By inclusion and exclusion this counts exactly the copies using both actual leaf edges. Both must be terminal edges of the witness. If one were the short arm, the two roots would be adjacent, contrary to the recorded placements. They therefore terminate the two long arms. Their two roots force the unique common neighbour c as the centre. The third edge out of c can go to any core neighbour except u and v. Each choice gives a different edge subset, so the count is zero versus one or two.

**Controls on coverage.** An independent enumeration by Burnside’s lemma reproduced all 57 nonempty order and family counts. The Burnside calculation uses the same list of fifteen kernels. It enumerates their symmetries and fixed placements separately. Run python burnside.py and python trees.py after the primary computation to repeat these checks.

These checks test finite coverage and arithmetic. The proof for arbitrarily large graphs depends on the preceding structural arguments.
