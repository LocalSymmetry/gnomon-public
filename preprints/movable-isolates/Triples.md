# 4. Extending a permutation of triples through a colored graph

**Working draft.** This lemma is independent of reconstruction. The colors may name arbitrarily many outside vertices via their exact incident sets. The argument concerns unary colors and ordinary binary adjacency.

**Lemma.** Let a vertex-colored graph have its vertex set partitioned into $n\ge7$ triples. If the group preserving the graph, colors and partition induces a group containing $A_n$ on the triples, it induces $S_n$.

Take the preimage $H$ of $A_n$ and let $D$ be the kernel on the set of triples. Write $D_i$ for the image of $D$ on triple $i$, a subgroup of $S_3$. For a pair of distinct triples let $D_{ij}$ denote the joint image on their disjoint union, as a subgroup of $D_i\times D_j$. By two-transitivity its type is independent of the ordered pair up to relabeling.

The stabilizer $H_i$ of a triple induces exactly $D_i$ on its three vertices. In fact its image modulo $D_i$ is a solvable quotient of $A_{n-1}$, hence trivial. Here and below we use the elementary facts that $A_m$ is perfect and simple for $m\ge5$, and subgroups of $S_3$ are solvable.

Use maps in $H$ from one reference triple to all triples to number their vertices consistently with the reference colors and internal edges. If the pure permutations of triples preserving these numbers realize every even permutation, then every permutation works. Indeed $A_n$ is transitive on ordered pairs of distinct triples. All cross-adjacency matrices in these coordinates are then identical, including under exchange of the two indices.

## Independent local actions

If $D_{ij}=D_i\times D_j$ for one pair it holds for all pairs. Lift any even permutation through $H$. In the chosen coordinates its local maps belong to the corresponding $D_i$ by the stabilizer observation. On any particular two target triples correct both maps by one element of $D$. Thus the pure permutation preserves all adjacencies on that pair. Different pairs may use different corrections because the assertion to be checked is just equality of the two adjacency entries. This also covers trivial $D$.

## Proper joint images

Let $K_{i|j}$ be the image on $i$ of those elements of $D$ acting trivially on $j$. It is normal in $D_i$. It cannot equal $D_i$ in a proper joint image because both projections of $D_{ij}$ are surjective. If it is nontrivial, the only possibility is $D_i=S_3$ and $K_{i|j}=A_3$. Then the bipartite adjacency between the triples is constant since the independent kernels at both ends act transitively. This works for all pairs. The pure permutations preserve the whole colored graph.

Otherwise all $K_{i|j}$ are trivial. Each projection identifies $D$ faithfully with $D_i$, since an element fixing one triple pointwise fixes all others. Thus $D$ is isomorphic to $S_3,C_2$ or $C_3$. The centralizer $H_0=C_H(D)$ still projects onto $A_n$. Indeed $H/H_0$ embeds in the solvable group $\operatorname{Aut}(D)$, and $A_n$ has no nontrivial solvable quotient.

Choose the reference transports now in $H_0$. In these coordinates $D$ acts diagonally, by the same local permutation on every triple. All local maps of $H_0$ centralize that local action. For $D\cong S_3$ the centralizer is trivial and we are done.

## Removing the cyclic shifts

In the remaining cases write $D=C_p$, $p=2,3$. In $S_3$ the centralizer of the nontrivial cyclic group is the group itself. The shift notation in $C_2$ describes a transposition with its third point fixed. A lift $h\in H_0$ of $\pi$ has a shift $t_i(h)\in C_p$ from each source triple $i$ to its target. Two such lifts differ by a constant shift. If $\pi$ fixes both $i,j$, then
$$
 t_i(h)-t_j(h)=0 .
$$
Indeed this difference is a homomorphism from the two-point stabilizer in $H_0$ to $C_p$ vanishing on $D$, so factors through the perfect group $A_{n-2}$.

It follows that for every ordered pair $i\ne j$ there are values $e_{ij}\in C_p$ with
$$
 t_i(h)-t_j(h)= e_{\pi i,\pi j}-e_{ij}.
$$
Specifically take the difference of shifts on a transport from one fixed ordered base pair to $(i,j)$. The stabilizer calculation makes this well-defined, and composition gives the formula.

By two- and three-transitivity, $B=e_{ij}+e_{ji}$ and $T=e_{ij}+e_{jl}+e_{li}$ are constant on distinct ordered pairs and triples respectively, since the shift differences telescope. The reversed triangle gives $2T=3B$. Put $c=T-B$, fix an index $b$, and define $u_b=c$, $u_i=e_{ib}$ for $i\ne b$. The triangle with $b$ gives
$$
 e_{ij}=u_i-u_j+c .
$$
For pairs involving $b$ this uses $2c=B$ and needs no division in either characteristic.

Change the numbering within triple $i$ by using the old coordinate shifted by $u_i$ for each new coordinate. The new shifts are $t_i(h)+u_i-u_{\pi i}$, all equal by the displayed formulas. The diagonal action of $D\subset H_0$ removes that common shift. Every pure even permutation now acts, which gives every permutation by the ordered-pair argument. This proves the lemma.
