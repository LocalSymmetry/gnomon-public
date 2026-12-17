# Invisible tensors in Lean 4

16 December 2026. [Filtered.lean](Filtered.lean) formalizes both claims of [Theorem 1](Theory.md), a weighted support bound and the terminal-layer rigidity criterion. The proofs work over any field on any two finite types, including empty types. No restriction on characteristic or field cardinality is imposed.

## What passed

| Lean theorem in namespace Gnomon | Mathematical content |
|---|---|
| first_detection | Finds a first detecting left test at grade $i\le t$, allowing arbitrary tests at the cap $t$. Every column kills earlier left tests and the nonzero contraction kills right tests below $t-i$. |
| decomposition | A hidden matrix is a sum of at most as many allowed products as it has nonzero columns. |
| hidden_iff_sum | A matrix is hidden exactly when it is a finite sum of products of vectors from complementary one-sided kernels. |
| product_witness | Every nonzero hidden matrix admits a nonzero allowed product of no larger support. |
| weighted_bound | A sum of valid column-specific support lower bounds over a nonzero contraction's support is a lower bound for the matrix weight. This permits shortened codes on legal subsets. |
| distance_formula | Exact minimum support of the hidden space, with infinity when no nonzero witness exists. |
| top_layer | At total cost $a+b$, if all tests are available respectively at $a$ and $b$, the column and row kernel conditions are necessary and sufficient. |
| rigid_top | If one-sided lower bounds are $m>0,n$ and a nonzero terminal matrix has weight at most $mn$, it is a single outer product of two vectors in the required kernels. |

## Conventions

The predicates $E_i,F_j$ specify tests of each grade. They need not be nested. The left kernel called silent at grade $i$ annihilates all tests of grades strictly below $i$. For nested subspaces this is precisely $E_{i-1}^\perp$, with the whole space at zero. The predicate hidden means that all products with grade sum strictly below $t$ have zero contraction. A permitted tensor is an outer product with factors silent at $i,t-i$ for some $0\le i\le t$. Expressing the tensor-space sum through finite lists of such outer products avoids requiring any particular basis or tensor library. The Hamming weight of a matrix is the sum of the Hamming weights of its columns.

For $\mathcal K_t$ the hidden space, and $U_i,V_j$ the one-sided kernels, the formal distance equality is

$$
d(\mathcal K_t)=\min_{0\le i\le t}d(U_i)d(V_{t-i}).
$$

The extended naturals include $\infty$. Each distance is the infimum over the subtype of nonzero admissible vectors or matrices. The empty spectrum has infimum infinity, and distance_ne_zero ensures no zero times infinity case arises in the product.

## Elimination argument

Choose the first detecting test and write $v=e^\top M$. Pick any $y$ with $v(y)\ne0$. The product $M[:,y]\otimes(v/v(y))$ is permitted. Subtracting it kills column $y$, creates no new nonzero column and preserves invisibility. Induction on the number of nonzero columns gives the decomposition. The support argument separately chooses a minimum-weight column among the columns indexed by the support of $v$. For rigidity one bounds the number of nonzero columns, then cancels a single entry in a linear combination of two rows. The resulting row has support below the right-hand minimum, so vanishes.

See [README.md](README.md) for reproduction and [Filtered.log](Filtered.log) for the seven principal axiom reports. They list only propext, Classical.choice and Quot.sound.
