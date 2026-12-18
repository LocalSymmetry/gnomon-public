# Odd-characteristic plane distance and the two-sign theorem

LocalSymmetry / Gnomon · 17 December 2026 · Working draft under review

> **Logical structure:** **Part A (§§1–3)** is completely self-contained and establishes the unconditional minimum-weight theorem $d(\mathcal{C}_1(2,q)^\perp) = 2q - (q-p)/(p-1)$ and the two-symbol / bisecant theorem without using tensor flattening, inseparable rational maps, or ramification bounds. **Part B (§§4–5)** establishes the global $p$-power equality vector and collinearity for prime $e$ or $e = 4$.

Let $q=p^e$ for an odd prime $p$, $e\ge1$. The points of the Desarguesian plane $\mathrm{PG}(2,q)$ carry values in $\mathbb F_p$. The word must sum to zero on every line. Put
$$
h=\frac{q-p}{p-1},\qquad d_0=2q-h.
$$

**Theorem.** The least positive support size is $d_0$. At equality exactly two opposite nonzero values occur, every line containing both is a bisecant, and an additional structural conclusion holds. Give value $+1$ to the larger sign class $A$ and $-1$ to $B$ by scaling, with $a=|A|\ge b=|B|$. Put $\delta=q-a$, so $b=q-h+\delta$. Then
$$
0\le\delta\le h/2.
$$
There is a homogeneous vector $L$ of $p$th powers of degree $\delta$ on the dual plane. Its restriction to each dual $B$ line gives a base-point-free map into that line, with fixed points exactly the $\delta+1$ distinct crossings with other $B$ lines. This includes a constant map if $\delta=0$, in which case all of $B$ is collinear.

The numerical upper bound, including the graph construction below, is classical. We give a lower-bound argument for arbitrary alphabets within $\mathbb F_p$ and study equality. No bibliographic priority claim or formal certificate is intended.

## Part A — Unconditional Distance and Two-Symbol Theorem

### 1. Preliminary count

For the upper bound, use the $q$ affine points $(x,x^p)$ with value $1$. Their determined directions are the $(q-1)/(p-1)$ nonzero $(p-1)$st powers. In such a direction every occupied affine line has $p$ points of the graph, by the kernel of $x\mapsto x^p-mx$ for slope $m$. In each other direction, including the vertical, every affine line has one. Give value $-1$ to the $q-h$ other points at infinity. The line at infinity sums to zero as $p\mid(q-h)$. See [Lavrauw, Storme and Van de Voorde, Theorem 4.14 and Corollary 4.15](https://cage.ugent.be/geometry/Files/357/codessurvey2.pdf).

Suppose $0<d\le d_0$. Each line through a marked point needs at least one other mark. Without a bisecant through that point we would have $d\ge1+2(q+1)>d_0$. Thus its opposite value occurs. Summing all the line equations through one point also shows that the total word sum vanishes.

**Prime field.** For $q=p$, choose a line disjoint from the support as infinity. Such a line exists since the average number of marks on a line is less than two and no line has just one. On the affine plane, line indicators span all polynomial functions of total degree at most $p-1$. Indeed the indicator of $l=c$ for a nonzero linear form $l$ equals $1-(l-c)^{p-1}$, and summing the indicators of parallel lines with weights $c^i$ gives $l^i$. For $i\le p-1$ the powers $(x+my)^i$ span all homogeneous forms of degree $i$ by Vandermonde and invertibility of all the binomial coefficients. The orthogonal complement consists precisely of polynomials of total degree at most $p-2$ by dimensions and the vanishing of the sums over the plane of monomials of total degree less than $2(p-1)$.

Some affine line must also be empty. Otherwise every affine line has exactly two marks by parallel classes and $d\le2p$. The pencil at a marked point would give $d=p+2<2p$. Let $r\ge1$ be the number of empty lines in a parallel class. Each of their linear equations divides the representing polynomial because the restricted degree is below $p$. Thus $r\le p-2$ and each remaining line in the class has at least $r+2$ marks, giving
$$
2p\ge d\ge(p-r)(r+2)=2p+r(p-2-r).
$$
Hence $r=p-2$ and $d=2p$. The polynomial is a constant times the product of these $r$ factors, so the two remaining lines carry constant opposite values. Here $\delta=0$ and a constant vector representing the common intersection of all dual $B$ lines gives the asserted map. This is the classical prime-field case. We may henceforth take $q\ge p^2$.

**Choice of scale.** Let $S\subseteq\mathbb F_p^*$ be the set of nonzero symbols in the word, $s=|S|$. The pencil argument gives $S=-S$. Take any scale $\lambda$ for which the rescaled word contains $-1$, hence also $1$. For every marked point $i$ write $w_i$ for the integer in $[1,p-1]$ representing its rescaled value. Let $a_1$ be the number with $w_i=1$. Both $w_i$ and $a_1$ depend on the scale. On every occupied line the sum of the $w_i$ is a positive multiple of $p$. Summing the excess over $p$ on a pencil at a point of weight one gives
$$
D=D_\lambda=\sum_i w_i-(p-1)q-p\ge0, \qquad p \mid D_\lambda.
$$
Since the total word sum vanishes in $\mathbb F_p$, the integer sum $\sum_i w_i$ is divisible by $p$, so $p \mid D_\lambda$ for every allowed scale. Applying this also at scale $-\lambda$ gives
$$
0\le D_\lambda\le D_\lambda+D_{-\lambda}
=pd-2(p-1)q-2p\le(p-2)h<q.
$$

### 2. A low-degree invariant

Use dual coordinates $X=(X_0,X_1,X_2)$, put $Y=X^{[q]}$ and $M=X\times Y$, with brackets denoting entrywise powers. Each marked point gives a rational linear form $\ell_i$ on the dual plane. Set
$$
P=\prod_i\ell_i^{w_i},\qquad n=p-2.
$$
Then
$$
\nabla P=QM,\qquad Q=\mathcal L_X(M),                                      \tag{1}
$$
where $\mathcal L_X(Z)$ is homogeneous of degree $n$ in three formal variables $Z$ and its coefficients are homogeneous $p$th powers of degree $D$ in $X$.

Indeed $X\cdot\nabla P=0$ by Euler. The dot product with $Y$ is $P$ times the sum of $\ell_i^{q-1}$ weighted by $w_i$. This sum vanishes on rational vectors by the line equations and the vanishing total. Its individual degrees are below $q$, so interpolation makes it identically zero. Over the fraction field the common orthogonal complement of $X, Y$ has dimension one, generated by $M$, so $\nabla P = (A/B)M$ for relatively prime polynomials $A, B$. The components of $M$ are coprime since they have only finitely many common projective zeros over the algebraic closure; hence any irreducible divisor of $B$ would divide all three components of $M$, contradiction. Thus $B$ is constant, proving the first identity with $Q$ polynomial of degree $n(q+1)+D$. On $\ell_i=0$, the order of $Q$ is exactly $w_i-1$ by differentiating $P$ transversely and using coprimality of the components of $M$.

For **every** rational vector $v\ne0$ the directional derivative $\partial_v^pP=0$ in characteristic $p$. Also $\partial_v(v\cdot M)=0$, and $v\cdot M$ is a nonzero polynomial. Thus $\partial_v^{p-1}Q=0$. Interpolation in $v$ is valid since $p-1<q$. All mixed derivatives of order $p-1$ vanish, as each multinomial coefficient of order $p-1$ is nonzero modulo $p$. The sum of the least residues modulo $p$ of the exponents of any term of $Q$ is therefore at most $p-2$. Otherwise one of the indicated derivatives could not vanish, since distinct surviving monomials remain distinct. The total degree is congruent to $p-2$, so every monomial has residue sum exactly $n$.

The curl of $QM$ equals
$$
X(Y\cdot\nabla Q)-Y(X\cdot\nabla Q)-2QY=X(Y\cdot\nabla Q).
$$
It vanishes because $QM$ is a gradient. Work formally with variables $x$ replacing the residue part of each monomial of $Q$, and variables $W$ replacing $X^{[p]}$. The resulting polynomial has degree $n$ in $x$ over $\mathbb F_q[W]$. It is killed by $Y\cdot\nabla_x$ with $Y=W^{[q/p]}$, as the residue degrees after differentiation are smaller than $p$ and substitution is injective on this span.

Here is the required invariant-ring argument in detail. Split the coefficients by the monomial basis of $\mathbb F_q[W]$ over $\mathbb F_q[Y]$ with each $W$ exponent below $q/p$. Each resulting polynomial $f(Y,x)$ is invariant under $x\mapsto x+tY$, by Taylor expansion of degree $n<p$. The invariant belongs to the subring generated by $Y$ and $Z=x\times Y$. Indeed
$$
U=\mathbb F_q[Y,Z]/(Y\cdot Z)
$$
injects into $\mathbb F_q[Y,x]$ via this substitution. One sees this on inverting $Y_0$, where $Z_1,Z_2$ are free coordinates along with $x_0$, and the defining relation is irreducible. On this chart translating $x_0$ to zero gives $f\in U[1/Y_0]$. Also $U/(Y_0)$ injects after reduction modulo $Y_0$, by the same argument inverting $Y_1$, since $Y_1Z_1+Y_2Z_2$ is irreducible. Thus if a numerator of $f$ in $U$ is divisible by $Y_0$ in the larger ring, it was already divisible by $Y_0$ in $U$. All denominators cancel. Assign two compatible gradings on $\mathbb F_q[W, Y, x, Z]$: total weights $\operatorname{wt}(x_j) = 1$, $\operatorname{wt}(W_j) = p$, $\operatorname{wt}(Y_j) = q$, $\operatorname{wt}(Z_j) = q+1$, and residue degrees $\deg_{\mathrm{res}}(x_j) = \deg_{\mathrm{res}}(Z_j) = 1$, $\deg_{\mathrm{res}}(W_j) = \deg_{\mathrm{res}}(Y_j) = 0$. The relation $Y \cdot Z = 0$ is homogeneous for both gradings. Extracting the component of residue degree $n$ and total weight $n(q+1)+D$ yields a polynomial homogeneous of degree $n$ in $Z$ whose coefficients in $W$ have weight $D$; substituting $W = X^{[p]}, x = X$ (using perfection of $\mathbb F_q$) proves (1) with homogeneous $p$-th-power coefficients of degree $D$ in $X$ (including $D = 0$).

### 3. The crossing count

Fix any marked line $\ell_i=0$ in the dual plane and use rational coordinates in which it is $X_0=0$. A rational linear change preserves (1) up to the corresponding basis change and nonzero constants, since the cross product transforms by the inverse transpose times the determinant. Write $X=(x,u,v)$. Modulo $x^p$ we have
$$
M\equiv(uv^q-vu^q,-xv^q,xu^q),
\qquad \mathcal L_X\equiv\mathcal L_{(0,u,v)}.
$$
Expand
$$
\mathcal L_{(0,u,v)}(Z)=\sum_{r=0}^n Z_0^{n-r}H_r(u,v;Z_1,Z_2),
$$
where $H_r$ has degree $r$ in its last variables. Since $Q$ vanishes on the chosen line to order exactly $w_i-1<p$, we have $H_r(u,v;-v^q,u^q)=0$ for $r<w_i-1$, with a nonzero result at $r=w_i-1$. Because the coefficient degree in $(u,v)$ satisfies $D < q$, exponent blocks modulo $q$ are injective on these sums: expanding $H_r(u,v;-v^q,u^q)$ separates the terms of distinct $Z_1, Z_2$-degrees, forcing $H_r = 0$ for every $r < w_i - 1$.

Write $b_i$ for the normal to $\ell_i=0$, so $\ell_i=b_i\cdot X$. In invariant language, on this line the degree of $\mathcal L_X(Z+Tb_i)$ in $T$ is at most $n-(w_i-1)$. In particular $w_i=p-1$ gives invariance under translation along $b_i$, while $w_i\ge2$ gives $\mathcal L_X(b_i)=0$.

**Excluding extra symbols.** Choose $i$ with $w_i=p-1$. The binary form
$$
f_i(u,v)=\mathcal L_{(0,u,v)}(0,v,-u)
$$
is nonzero by a separate modulo-$p$ residue-degree injectivity argument: every coefficient of $H_n(u,v; Z_1, Z_2)$ is a $p$-th power in $(u,v)$, while $n = p - 2 < p$, so the distinct monomials $v^j (-u)^{n-j}$ carry pairwise distinct exponent pairs modulo $p$ and cannot cancel. Its degree is $D+n$. At a crossing $C=(0,u_0,v_0)$ with any other marked line $\ell_j=0$ of weight $w_j\ge2$, the form $\mathcal L_C$ vanishes at $b_j$ and is invariant under translation along $b_i$. By homogeneity it vanishes on $\langle b_i,b_j\rangle=C^\perp$, which contains $(0,v_0,-u_0)$. Thus each such crossing is a zero of $f_i$. The remaining lines in the primal pencil through $i$ require a weight-one point each. It follows that
$$
q+1\le a_1+D_\lambda+p-2.
$$

Average over the $s$ allowed scales. Each symbol in $S$ becomes $1$ at exactly one of them. Also the scales occur in opposite pairs. Therefore
$$
q+1\le \frac{d}{s}+\frac{pd}{2}-(p-1)q-2.
$$
If $s\ge4$ this implies $(2p+1)d\ge4pq+12$. This is impossible since
$$
(2p+1)d_0-4pq-12=2p-3h-12<0
$$
by $h\ge p$. Hence $s=2$.

**Two opposite symbols.** Normalize the larger class $A$ to $+1$ and the other class $B$ to $-1$, with the notation of the theorem. Put $F=\prod_{i\in A}\ell_i$ and $G=\prod_{i\in B}\ell_i$. Now $P=FG^{p-1}$, $D=a+(p-1)b-(p-1)q-p$, and $D\le (p-2)h/2$ since $b\le d/2$.

At any crossing $C$ of two $B$ lines the two independent normal directions span $C^\perp$. Consequently $\mathcal L_C(Z)$ is a scalar multiple, possibly zero, of $(C\cdot Z)^n$. On a chosen $B$ line, relabel the binary variables $u,v$ as $s,t$ from now on. At a crossing $C=(0,s_0,t_0)$ the coefficients are constant through order $p-1$ in local parameters since they are $p$th powers. The specialization $(C\cdot(0,t,-s))^n$ has order $n$, so the crossing is a zero of $f_i$ of order at least $n$ even if its scalar vanishes.

The number $m_i$ of distinct crossings on this line is the number of joins from the corresponding point of $B$ to other $B$ points. All the remaining lines of its pencil need a positive each. Therefore
$$
q+1-a\le m_i\le 1+D/(p-2),
\qquad
(p-1)d\ge (2p-3)q+p.
$$
The last inequality gives $d\ge d_0$. At equality $m_i=\delta+1$ on every line, all its crossings are roots of exact order $n$, and there are no further roots. Every line containing a negative without another negative takes exactly one positive, exhausting all positives at each such pencil. This proves the mixed-line claim. The parameter equations give $D=n\delta$ and $0\le\delta\le h/2$.


## Part B — Global Equality Vector and Frobenius Descent

### 4. Why equality gives one global vector

At equality $f_i$ is a nonzero constant times $Z_i^n$ for a squarefree binary form $Z_i$ of degree $\delta+1$ with all roots rational. In a rational chart avoiding the roots at infinity, write $Z_i$ as $Z(z)$. Every local coefficient of order $p-1$ in $f_i$ vanishes, since $f_i$ is a combination of polynomials of degree at most $p-2$ with $p$th-power coefficients. At a root $c$ of $Z$ the coefficient of $(z-c)^{p-1}$ in $Z^n$ is
$$
\frac{n}{2}Z'(c)^{n-1} Z''(c).
$$
Thus $Z''$ vanishes at every root and hence identically. It follows that $Z(z)$ has only exponents zero or one modulo $p$. Since $D=n\delta$ is divisible by $p$, we have $p\mid\delta$. Homogeneously,
$$
Z_i(s,t)=tU_i(s,t)-sV_i(s,t)
$$
with $U_i,V_i$ homogeneous $p$th powers of degree $\delta$ having no common zero, since such a zero would give a multiple root of $Z_i$. The same residue separation used for $f_i$ shows that $\mathcal L_{(0,s,t)}(Z)$ is a constant times $(U_i Z_1+V_i Z_2)^n$. In particular the coefficients of $\mathcal L_X$ do not vanish simultaneously anywhere on any $B$ line.

Polarize the form $\mathcal L_X$ to a symmetric tensor of order $n$, dividing the monomial coefficients by their multinomial coefficients, all invertible. Every two-row, two-column minor of its flattening into one index against the other $n-1$ vanishes along every $B$ line. Each minor has degree at most $2D<b$ since
$$
b-2D=q-h-(2p-5)\delta\ge q-(p-3/2)h=p+h/2>0.
$$
They vanish identically. For $n=1$ the rank assertion is automatic. Thus the tensor has rank one over the rational function field, by symmetry. Flattening rank one gives one common vector direction in the first position and hence in all positions. Taking a primitive polynomial representative $L$ of that direction gives
$$
\mathcal L_X(Z)=c(X)\,(L(X)\cdot Z)^n.
$$
The coordinate ratios of $L$ are ratios of $p$th powers by the flattening. Taking a column of the flattening and removing its common factor makes its entries homogeneous $p$th powers. By primitivity $c$ is polynomial, since the entries $L_j^n$ have no common factor. In fact $c$ is a nonzero constant, because a nonconstant homogeneous factor would meet a $B$ line over the algebraic closure and all coefficients would vanish there. Thus $\deg L=\delta$ and
$$
Q=c\,\det(X,X^{[q]},L)^n.
$$
The vector takes each $B$ line into itself by the normal-direction independence, and has no base point on those lines. The fixed-point form on each such line is proportional to $Z_i$. For $\delta=0$ every point of $B$ has exactly one joining line to all others, so $B$ is collinear. This completes the theorem.

### 5. Further local consequences

Put $Q_0=\det(X,X^{[q]},L)$ and $H_0=Q_0/G$. This quotient is polynomial and has degree $h+1$. At a rational dual point $C$ lying on $j\ge2$ marked lines, the polynomial $H_0^n$ has order $j-2$, also on restriction to each of those lines. Indeed division of the gradient identity by $G^n$ gives
$$
G\nabla F-F\nabla G=cH_0^n(X\times X^{[q]}).
$$
At $C$ the left side has order at least $j-1$, attained on restriction to any marked line since only the derivative of its own linear factor survives. The cross product has order one also along that line. In particular every pure occupied line of the original plane has size divisible by $p$ and congruent to $2$ modulo $p-2$.

Suppose $\delta>0$, and write $L=V^{[\rho]}$ for the largest power $\rho$ of $p$ admitting this representation, and $k=\delta/\rho$. Whenever $b \cdot L(X) = 0$ along a dual $B$-line, taking $\rho$-th roots gives $b^{[1/\rho]} \cdot V(X) = 0$ there; hence the restriction of $V$ maps that $B$-line into its inverse-$\rho$-Frobenius twist. At any crossing of $j$ dual $B$ lines, the local degree of the restriction of $V$ to each incident line is
$$
E=\frac{(p-1)j-p}{(p-2)\rho}.                                      \tag{2}
$$
To verify this, use rational coordinates with the chosen line $x=0$ and crossing $(0,0,1)$, and twist the target coordinates for $V$ by the inverse $\rho$-power. The restriction of $Q_0/x$ has order $(j-1)+(j-2)/n$. In the chart $z=1$ it equals $L_y(0,t,1)-t^q L_z(0,t,1)$ up to sign. Indeed $L_x$ is divisible by $x^\rho$. The $z$ coordinate of $L$ at the crossing is nonzero by the fixed-point and base-point conclusions. Since all $\delta$ other pure joins through the corresponding negative point have at least $p$ negatives each,
$$
j\le b-(p-1)\delta=q-h-(p-2)\delta,\qquad
\frac{(p-1)j-p}{p-2}\le q-(p-1)\delta<q.
$$
This proves (2).

At least one restriction is separable. Otherwise every projective directional derivative would vanish at a crossing, since two distinct incident directions span its tangent plane. Every component of $V\times\partial_i V$, of degree at most $2k-1<\delta+1\le b$, would vanish on every crossing, then on every $B$ line, then identically. Every ratio of nonzero coordinates would be a $p$th power by the residue basis of the function field over $p$th powers. Primitivity would make all entries $p$th powers, contradicting the choice of $\rho$.

On each $B$ line, summing (2) gives
$$
0\le\sum(E-1)=\frac{q+\delta}{\rho}-(\delta+1)\le 2k-2.
$$
For the equality use $\sum(j-1)=b-1$. The last inequality holds by the ordinary derivative numerator on a separable restriction, and the middle expression is independent of the line. In particular
$$
(\rho-1)\delta+\rho\le q\le(\rho+1)\delta-\rho.
$$
Here $\rho=p$ is impossible since $\delta\le h/2$. Thus $\rho\ge p^2$ and $q\ge\rho^2$. There is an ordinary crossing with $E=1$ on each line. At any such crossing the local degree is $E = 1$ on every incident $B$-line, so the differential maps each incident tangent direction nontrivially onto the tangent direction of its inverse-$\rho$-Frobenius twist. Distinct incident lines have distinct twisted directions, so two independent source directions have independent images and the differential is invertible; its projectivization acts on the incident directions simultaneously as a projectivity (preserving cross ratios) and as the inverse-$\rho$-Frobenius map (transporting cross ratios by inverse Frobenius). Hence all cross ratios of those rational incident directions lie in $\mathbb F_q \cap \mathbb F_\rho = \mathbb F_{p^{\gcd(t,e)}}$ (where $\rho = p^t$). Normalizing three directions to $0, 1, \infty$ yields
$$
j_0=\frac{p+(p-2)\rho}{p-1}\le p^{\gcd(t,e)}+1.
$$
As $j_0>\rho/p+1$, we have $t\mid e$.

If $q=\rho^2$ these inequalities force $\delta=\rho$ and $V$ is linear and invertible. Then all $B$ coefficient points lie in a projective subplane of order $\rho$, possibly over the algebraic closure. Indeed their rays are fixed by the dual semilinear transformation, three of them are independent since $\delta+1>1$, and those three can be rescaled over the closure to fixed vectors, in whose basis any fixed ray has coordinate ratios in $\mathbb F_\rho$. Every line of that subplane through a $B$ point is a secant because there are $\rho+1$ such joins. All have $j_0$ negatives by linearity. Thus a subplane point outside $B$ would partition $B$ into groups of size $j_0$. But
$$
b=1+(\rho+1)(j_0-1)\equiv-\rho\pmod{j_0},\qquad \rho/2<j_0<\rho,
$$
a contradiction. Such an outside point exists since $j_0<\rho+1$.

Accordingly **if $e$ is prime or $e=4$, every two-symbol equality word has all smaller-class points on one line**. The prime field follows directly from $\delta\le h/2=0$. For larger exponents, an exception requires $q=\rho^m$ with $\rho\ge p^2$, $m\ge3$.

## 6. Consequences and literature

For every odd $q=p^e$ and $1\le t<n$, in both $\mathrm{PG}(n,q)$ and $\mathrm{AG}(n,q)$ the dual of the $p$-ary point versus $t$-flat incidence code has minimum weight
$$
q^{n-t-1}\left(2q-\frac{q-p}{p-1}\right).
$$
The projective formula follows from [Adriaensen, Theorem 1.11 and Corollary 1.12](https://arxiv.org/pdf/2601.12451). See [AllFlats.md](AllFlats.md) for an elementary derivation and the affine case.

The upper bound is the classical example from the difference of a blocking set and a line. Adjoin to the graph in §1 the directions determined by the graph. Each line meets this set in one point modulo $p$. Subtracting the indicator of the line at infinity leaves exactly the stated word. For the known scattered construction and projective/affine relationship see [Csajbók, Longobardi, Marino and Trombetti, §§3–4](https://link.springer.com/article/10.1007/s00493-026-00225-y). For prior work on symbol restrictions at order $p^2$ see [De Boeck and Van de Voorde](https://arxiv.org/abs/2203.16129). For the previously known distance results including the prime case see [Adriaensen, §§1.1–1.3](https://arxiv.org/pdf/2601.12451). These references do not establish priority relative to every concurrent manuscript.

Distance alone does not classify every higher-dimensional minimum word as a cylinder. The proof above makes no such inference.

