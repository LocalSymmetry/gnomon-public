# When can an equivariant discrepancy attain the unrestricted minimum?

Here is a direct consequence of the formalized support theorem for observations on any two finite transitive sets. This step is a paper proof over the reals.

Let a finite group $G$ act transitively on $X$ and on $Y$, preserving increasing exhaustive observation spaces $E_i,F_j$. Let $M\ne0$ be invariant under the diagonal action with all row and column sums zero. This applies, for example, to the difference of uniform laws on two distinct orbits of $X\times Y$. Suppose it is invisible below total cost $t$. Put $U_i=E_{i-1}^\perp,V_j=F_{j-1}^\perp$ as in [Theory.md](Theory.md). The ambient minimum is
$$
D_t=\min_{i+j=t}d(U_i)d(V_j).
$$

**Theorem.** If $G$ has at most one nontrivial homomorphism to $\{\pm1\}$, equality $|\operatorname{supp} M|=D_t$ forces a full rectangle and a rank-one product of two sign vectors transforming by the same nontrivial character. In particular if there is no such character, or either stabilizer contains an element where it is negative, the unrestricted minimum cannot be attained. For a difference of two orbit laws, equality forces these to be the only two orbits. The positive and negative cells have equal size.

**Proof.** Write $i$ for the first grade with nonzero left contraction and $j$ for the first with nonzero right contraction. Transitivity makes every column and every row nonzero. If $i\ge t$, each column lies in $U_t$, so the weight is at least $|Y|d(U_t)>D_t$, since $|Y|\ge2$ and $d(V_0)=1$. Thus equality needs $i<t$, and similarly $j<t$.

Every column lies in $U_i$. A nonzero contraction at grade $i$ belongs to $V_{t-i}$, so this latter space is nonzero. Equality gives
$$
|Y|d(U_i)\le D_t\le d(U_i)d(V_{t-i})\le |Y|d(U_i).
$$
Thus $V_{t-i}$ is a line of full support, since two independent vectors would permit cancellation at one coordinate. Similarly $U_{t-j}$ is a line of full support. Both transform by nontrivial real signs, because they are invariant lines containing nonzero contractions of zero total mass. Their characters agree by hypothesis.

Take $v=M^\top e\ne0$ at the first grade $i$. The vector $Mv$ transforms by that same character and is nonzero since $e^\top Mv=\|v\|^2$. A transitive permutation representation contains at most one line of a given character, as a function on the whole orbit is fixed by its value at one point. Hence $Mv\in U_{t-j}$. Its nonzero pairing with $e$ implies $i\ge t-j$. Now all columns lie in $U_i\subseteq U_{t-j}$, as required. Transitivity makes the magnitudes of the two sign vectors constant and zero sums balance their signs.

**Why the character hypothesis matters.** Let $G$ be the Klein four-group acting regularly on two copies of itself. Let $\alpha,\beta$ be distinct nontrivial sign characters and $\gamma=\alpha\beta$. Take constants in grade zero, $E_1=\langle1,\beta,\gamma\rangle$, $F_1=\langle1,\alpha,\gamma\rangle$, and both spaces full in grade two. At $t=3$ the matrix
$$
M=\alpha\alpha^\top+\beta\beta^\top
$$
is invisible. Its support consists of precisely two translation orbits with opposite signs. The one-sided distances at grades one and two are 2 and 4 respectively, so the ambient minimum is 8. It attains 8 at rank two. Thus this conclusion needs information beyond the observation dimensions.

For a symmetric boundary group on at least two points, the unique possible nontrivial character is the ordinary sign, as all transpositions are conjugate and generate the group. In applying the theorem the actual group must satisfy the hypothesis. A smaller exterior stabilizer may have many independent sign characters.
