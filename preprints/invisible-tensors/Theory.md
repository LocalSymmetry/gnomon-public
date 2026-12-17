# What low-cost observations force

Gnomon working theorem, 16 December 2026. These are paper proofs. The ingredients include standard filtered linear algebra, tensor products of linear codes and equality in the averaging inequality. No literature priority is asserted.

## 1. The observation spaces

Take increasing spaces of functions $E_i\subset k^X,F_j\subset k^Y$ on finite sets, zero for negative indices and eventually full. Cost is additive on products. A matrix $M$ represents a signed discrepancy by $e^\top M f$. Invisible below $t$ means that all these contractions vanish when $i+j<t$. This formulation needs no symmetry, cardinality or probability assumptions.

Write $U_i=E_{i-1}^{\perp},V_j=F_{j-1}^{\perp}$ under the coordinate pairing. Write $d(W)$ for minimum nonzero support, with $d(0)=\infty$. Let $a,b$ be the first full grades. Negative observation indices are harmless, so $U_0=k^X,V_0=k^Y$.

**Theorem 1.** The space of invisible matrices and its exact minimum support on the full rectangle are
$$
\mathcal K_t=\sum_{i+j=t,\ i,j\ge0} U_i\otimes V_j,\qquad
d(\mathcal K_t)=\min_{i+j=t,\ i,j\ge0}d(U_i)d(V_j).
$$
In particular the minimum for many independent blocks is obtained by minimizing the product of their local distances over all allocations of total order $t$.

**Proof.** Choose adapted bases of tests and the corresponding dual bases of measures. The allowed basis tensors are precisely those with grade sum at least $t$, which gives the first assertion. For nonzero $M$ choose the least $i$ with $e^\top M\ne0$ for some $e\in E_i$. Every column lies in $U_i$. The nonzero contraction lies in $V_{\max(0,t-i)}$, forcing at least that many nonzero columns as its minimum support. If $i>t$ use $U_i\subset U_t$. Conversely a product of minimizing vectors attains every finite candidate. Iterate on the remaining blocks. This does not require a basis simultaneously minimizing supports.

For a legal relation $R\subset X\times Y$, let $R_y$ be the permitted rows in column $y$. The same proof gives a potentially stronger bound. For each $i$ take the minimum over $0\ne v\in V_{t-i}$ of
$$
\sum_{y\in\operatorname{supp}v}d(U_i\cap k^{R_y}),
$$
then minimize over $0\le i\le t$. The spaces on subsets are extended by zero. The formula is now a lower bound. Illegality of one cell can destroy the product attaining the unrestricted minimum.

## 2. The top layer and a gluing test

At $t=a+b$ there is only $U=U_a,V=V_b$. Every column must be in $U$, every row in $V$, and those conditions suffice. For rank $r>0$ let $d_r(W)$ be the least size of the union of supports of an $r$-dimensional subspace. The column and row spaces imply
$$
|\operatorname{supp}M|\ \ge\
\max\{d_r(U)d(V),d_r(V)d(U)\}.
$$
Indeed at least $d_r(U)$ rows are nonzero and each has weight at least $d(V)$. Interchange sides for the other inequality. In particular equality at $d(U)d(V)$ forces a full legal rectangle and a rank-one product of minimum vectors. An $r>1$ subspace on a minimum support would allow cancellation of one coordinate, contradicting minimality.

Here is a finite test with no global basis construction. For each column shorten $U$ to its allowed rows, and for each row shorten $V$ to its allowed columns. Remove any cell on which either space vanishes identically. Iterate to stability. A feasible matrix loses no nonzero entries. If every remaining local space is a line, choose a nonzero local vector $u_y$ or $v_x$ at each incident vertex. All its surviving entries are nonzero by stability. A global matrix is exactly a solution
$$
c_y u_y(x)=b_x v_x(y)\qquad ((x,y)\in R_{\rm remaining}).
$$
On each component propagate a scalar from a root along a spanning tree. Each extra edge requires the product of directed ratios around its cycle to equal one, using reciprocal ratios backwards. Each consistent component gives one dimension, each inconsistent component gives zero. An empty relation rules out ambiguity. In higher local dimension the analogous system is linear and pruning alone need not decide it. Symmetry, prescribed signs and orbit weights must still be checked.
