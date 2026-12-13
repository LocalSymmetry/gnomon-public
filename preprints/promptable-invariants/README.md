# How much noise can an equality pattern survive?

**LocalSymmetry / Gnomon · 13 December 2026 · AI-assisted research note**

**Status.** Proof candidate for independent review. The proofs below are elementary. The supporting Python tests are exact finite checks. No Lean certificate, independent human review or priority claim is asserted.

[Research guide, interactive lab and open questions](lab/README.md) · [Seventeen model tests](lab/models.md)

## The question

Imagine that we lose the names of all colors. For every triple of labeled objects we keep one bit, set exactly when two of the three colors agree and the third differs. Some of the bits are wrong and others are missing. How precisely can a fixed circuit answer questions about the original color classes?

For example, at $n=9$ there are 30 integer partitions. Two extreme shapes give the same observations, leaving 29 distinguishable shapes. Even with three wrong bits, a decoder can recover the shape up to that ambiguity. A fixed finite ReLU network needs exactly 29 real prompt coordinates to approximate **arbitrary** bounded scalar questions on those shapes to arbitrary accuracy. Individual tasks can require much less.

| Object | Statement |
| --- | --- |
| Observations | One bit on each **labeled** unordered triple. Global totals alone do not suffice. |
| Minimum distance | $2$ at $n=5$ and $n-2$ for $n\ge6$ |
| Closest pairs | For $n\ge7$, precisely a merge of two singleton blocks, up to the extreme-word ambiguity |
| Decoder | Corrects every pattern of $e$ flips and $s$ known erasures with $2e+s<d$, in polynomial time |
| Prompt size | $p(n)-1$ for all scalar tasks on distinguishable shapes, where $p$ is the integer partition function |

The error budget is a worst-case promise. A count of two independent types of damage is convenient because an erasure gives away its position and an undetected flip does not.

For a complementary experiment on what is lost when item identities are discarded, see [How many observations does a prompt need?](moments/README.md). At 90 items even the complete anonymous six-draw law can miss the number of classes.

## 1. The observation map

On a labeled set $V$ of size $n$, let $P$ be a set partition. Define $T(P)$ on triples by

$$
T(P)_{ijk}=\mathbf 1[\,|\{P(i),P(j),P(k)\}|=2\,],
$$

where $P(i)$ is the block containing $i$. Write $C_n$ for the set of distinct words $T(P)$ with Hamming distance. All singleton blocks and one universal block both give zero. Only **after** recovering a labeled partition do we forget the labels and keep the unordered list of block sizes.

**Reconstruction lemma.** For $n\ge5$, every nonzero word determines its partition uniquely. Only the two extremes give zero.

**Proof.** On four vertices the five possible block types $4,31,22,211,1111$ have respectively $0,3,4,2,0$ marked triples. In type $211$ the two marks intersect in an equal pair. In type $31$ the unique vertex in all three marks is the outsider, so the other three are equal.

For any nonextreme partition with at least three blocks, take one repeated pair and two vertices from different other blocks. With two blocks, one has at least three vertices, giving a witness of type $31$. Thus a repeated pair $i,j$ can be recognized directly from the word. Its other blockmates are exactly those $x$ with $T_{ijx}=0$. For outsiders $u,v$, $T_{iuv}=1$ exactly when $u,v$ agree. This recovers every block. At size four all three pairings of type $22$ mark every triple. ∎

## 2. Distance and equality cases

**Theorem.** The minimum distance of $C_n$ is $2$ for $n=5$ and $n-2$ for $n\ge6$. For $n\ge7$ there are exactly $\binom n2 B_{n-2}$ unordered closest pairs, where $B_j$ is the Bell number.

**Proof.** For $n=5$ the number of marks is

$$
\sum_{A\in P}\binom{|A|}{2}(5-|A|).
$$

Each term is divisible by three. Words at distance one would have weights differing by one. Two distinct partitions of type $32$ have words with a single zero in different positions, giving distance two.

For $n\ge6$, merging two singleton blocks $a,b$ changes exactly the $n-2$ triples containing both. Conversely, take two distinct words from partitions $P,Q$, let $D$ be their distance, and call $v$ clean when deleting $v$ makes the two restricted words equal. Write $z$ for the number of clean vertices.

**Two clean vertices.** Suppose $a,b$ are clean. The restrictions deleting $a$ have at least five vertices. By the lemma they are identical as partitions, or one is discrete and the other universal. The same alternatives hold on deleting $b$.

If the restrictions agree as partitions on both deletions, every pair comparison except possibly $ab$ agrees. Transitivity forces $a,b$ to be singletons in one partition and a doubleton in the other. Indeed, a third blockmate of either endpoint would force their comparison. If the restrictions on one deletion are opposite extremes, their common core $V\setminus\{a,b\}$ forces the opposite extremes on the other deletion in the same order. The universal side is then universal throughout, and the discrete side must have just the pair $ab$ to give a distinct word. Represent the zero word by the discrete partition. Both cases give the same singleton merge and $D=n-2$.

**At most one clean vertex.** Every differing triple survives precisely $n-3$ single-vertex deletions. Summing the distances after deletion gives

$$
(n-3)D \ \ge\ (n-z)d(C_{n-1}).
$$

For $n=6$ this says $3D\ge10$, so $D\ge4$. For $n\ge7$, induction gives $d(C_{n-1})=n-3$, hence $D\ge n-1$. Thus every closest pair for $n\ge7$ is covered by the two-clean-vertices case. The intersection of the differing triples recovers the merged pair. The remaining $n-2$ vertices carry an arbitrary common partition. The endpoint containing the doubleton is nonextreme, so the reconstruction lemma prevents double counting. ∎

**A circuit consequence.** An erasure of the whole star of a pair makes the endpoints indistinguishable. More generally, for budgets with $2e+s\ge d$, erase up to $s$ coordinates where a closest pair differs and split the remaining disagreements as evenly as possible. The received word can come from either endpoint with at most $e$ flips. For $n\ge6$ those endpoints can have different shapes.

## 3. Decoding without enumerating partitions

The distance guarantee gives uniqueness. The following procedure supplies an efficient decoder. See [triple_code.py](triple_code.py).

1. For a vertex $v$ form its link on $V\setminus\{v\}$, with the entry on $ij$ given by the observed bit on $vij$. The weighted incident damage at $v$ is twice its incident flips plus its incident erasures. The sum over vertices is $3(2e+s)<3n$. Some vertex has weighted damage at most two.
2. Try every vertex. For a link with no holes try no flip and all single flips. For a link with one or two holes try every filling and no flip. Skip links with more holes. The preceding average ensures that at least one true link occurs.
3. In a true link let $S$ consist of the other members of the block of $v$. Inside $S$ all entries are zero, from $S$ to its outside all are one, and the outside graph is a disjoint union of cliques. Thus a nonempty $S$ is one connected component of the **complement** of the link. Try the empty set and each such component. For each choice form one block from $v$ and $S$, and take the connected components of the induced outside link as the remaining blocks.
4. Re-encode each candidate and accept it if twice its disagreements on observed coordinates plus the number of erasures is below $d$. If none passes, reject. Two passing words would have mutual distance less than $d$ by the triangle inequality on the observed positions. Return the discrete representative for zero.

There are $O(n)$ choices of vertex, $O(n^2)$ link repairs per vertex, $O(n)$ blockmate candidates per repair, and $O(n^3)$ verification work per candidate. This yields a conservative $O(n^7)$ time bound. The code stores $O(n^3)$ input and temporary entries. A word outside the promise can be close to a different source, so an accepted label is guaranteed to represent the original only under the promise.

## 4. A sharp prompt dimension

Fix $n\ge5$, an arbitrary number of available colors at least $n$, and a task which depends only on block sizes and is constant on the two extreme shapes. Let $D=p(n)-1$. One common numeric prompt for a given task is supplied to **all** observations. Model weights and network size are fixed at this $n$. The prompt enters as real inputs. Outputs lie in $[-1,1]$.

**Proposition.** A finite ReLU decoder with $D$ prompt coordinates realizes every such task exactly on the guaranteed decoding region. No fixed finite ReLU network with fewer prompt coordinates can do so to arbitrarily small uniform error.

**Upper bound.** Encode each observed symbol, including erasure, by indicator bits. At fixed $n$ the discrete polynomial-time decoder can be unrolled into a Boolean circuit, using the discrete representative for zero. On bits, negation and the conjunction $\sigma(x+y-1)$ are implementable using affine maps and $\sigma(t)=\max(0,t)$. Weight the recovered histogram by block sizes. For each item $i$ keep the size $d_i$ of its own block before pooling. Then

$$
g_t=\sum_i \left(\sigma(d_i-t+1)-2\sigma(d_i-t)+\sigma(d_i-t-1)\right)
$$

is $t$ times the number of blocks of size $t$. All such vectors sum to $n$. For each allowed profile with weighted histogram $a$, use

$$
I_a=\sigma\left(1-\sum_t \sigma(g_t-a_t)\right).
$$

Exactly one selector equals one and all others vanish. For prompt coordinate $u_a$ use $\sigma(u_a+I_a-1)-\sigma(-u_a+I_a-1)$, which equals $u_a I_a$ on the stated domain. Sum these gates. The table of $D$ values can be large. A specified family of tasks, such as counts of triples, can use much smaller formulas. [prompt.py](prompt.py) evaluates the discrete stages and the explicit ReLU readout.

**Lower bound.** Fix one clean observation for each of the $D$ distinguishable shapes. Evaluate the network on all of them as a function of a shared prompt in $\mathbb R^d$. This map to $\mathbb R^D$ has finitely many affine pieces. For $d<D$ the image is contained in a finite union of proper affine subspaces. That closed union cannot contain the entire cube, so the image cannot be dense there. This argument concerns a fixed finite ReLU network. It gives no lower bound of this form for arbitrary discontinuous interpreters or a sequence of growing networks. ∎

## 5. Checks and scope

Run from this directory with Python 3.10 or later, assertions enabled.

```sh
python check.py
python prompt.py
```

[Expected output](results.txt) records the pair-distance checks through eight vertices and 353,702 six-vertex decoding tests. There are 202 codewords at six vertices. Per word the test covers 1,351 erasure-only patterns, including no erasure, and 400 patterns with a flip and zero or one erasure. A separate test uses 600 seeded configurations through sixteen vertices. The prompt check varies all signed selectors on all labeled partitions at sizes five through seven using a fixed allowed corruption per size. It checks the reference implementation, not a compiled hardware circuit.

For background on how a binary coloring of pairs determines homogeneous sets, see C. Piña and C. Uzcátegui, [Reconstruction of a Coloring from its Homogeneous Sets](https://doi.org/10.1007/s00373-022-02597-6). Here the pair coloring is restricted to equivalence relations, and the marks are exactly the nonhomogeneous triples. The partial-repetition predicate also appears in the transversal reduction of OpenAI’s [An exponential bound for sunflowers](https://github.com/openai/math/blob/main/preprints/An-exponential-bound-for-sunflowers-November-24-2026/paper.pdf). For context on invariant networks see [Wagstaff et al.](https://arxiv.org/abs/2107.01959) and for explicit programming of model weights see [Mehta et al.](https://arxiv.org/abs/2611.18114). These references motivate the questions. None is needed as a black box for the proofs.

The model assumes a complete indexed triple table before corruption. A lone image, a set of aggregate counts or a collection of unlabeled triples does not supply that table. Natural next questions concern the minimum useful observation designs, local noise budgets, and the size of circuits for restricted task families.
