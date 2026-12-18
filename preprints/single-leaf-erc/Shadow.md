# The marked vertex and its movable neighbors

Let \(C\) be a finite connected simple graph with minimum degree at least two. Write \(G_v\) for \(C\) with one new leaf \(x\) at \(v\). Suppose \(G_v,G_w\) have equal ordinary spanning edge decks, with \(m\ge4\) edges. Their isomorphism is equivalent to \(v,w\) being in one orbit of \(\operatorname{Aut}(C)\). This note gives necessary conditions for two distinct orbits to survive.

## Information available before choosing labels

The sole card with an isolate gives \(C\) after dropping that isolate. The increment from \(C\) to \(G_v\) in the number of unordered incident edge pairs is \(r=\deg_C(v)\), so both candidates have the same \(r\). A fixed subgraph with \(e<m\) edges can be counted by summing its counts in all cards and dividing by \(m-e\).

We also know the vertex deck. Every induced subgraph on all but one vertex has fewer than \(m\) edges since there are no isolates. For each pattern on that many vertices with fewer than \(m\) edges, count all its copies and subtract the contributions of induced strict supergraphs, in decreasing edge count. The triangular system has diagonal one when copies are counted up to automorphisms of the pattern. Exactly one vertex deletion produces an isolate, namely deletion of the marked vertex. Removing the isolate yields
\[
K=C-v\simeq C-w.
\]

Fix a labeled copy of \(K\). A restoring set \(T\) is an \(r\)-subset of vertices whose attachment to a new vertex \(z\) yields \(C_T\simeq C\). Put
\[
D=\{i:\deg_K(i)=1\},\qquad
k=r-|D|,\qquad \Gamma=\operatorname{Aut}(K).
\]
Every \(T\) contains \(D\). Its movable part \(U=T\setminus D\) has size \(k\). Restoring pairs of the form \((C_T,z)\) are isomorphic as rooted graphs exactly when their movable parts are in one \(\Gamma\)-orbit. In particular \(k=0\) proves uniqueness.

## A legal observation of the entire shadow

For \(k>0\), retain cards with no isolate, exactly one leaf and degree \(r\) at the leaf's neighbor. The leaf edge cannot have been deleted. The neighbor of the original leaf lost one degree, so the deletion was incident to it. The other endpoint must originally have degree at least three in \(C\), since otherwise there is a second leaf. Conversely every such deletion qualifies. These endpoints are exactly the movable neighbors.

Drop the leaf and its neighbor, identify the rest with the fixed \(K\) by **all** isomorphisms, and record the residual neighborhood of the removed neighbor inside \(K\), excluding \(D\). This uses only card data. After division by \(|\Gamma|\) the resulting counts on \((k-1)\)-subsets are
\[
\sum_{U\supset R}\mu(U),\qquad |R|=k-1,
\]
where \(\mu\) is the uniform probability measure on the candidate's orbit of movable sets. Indeed each relabeling produces one deletion at every movable element.

Thus distinct candidates give a nonzero difference \(f\) of two uniform orbit measures, supported on restoring states, with \(\sum_{U\supset R}f(U)=0\) whenever \(|R|<k\). The lower levels follow by summing the top-level equations and dividing by the common positive multiplicity.

### Degree and orbit tests

For \(k\ge2\), the one-point marginal at each vertex is equal. In particular both orbits have the same count \(m_O\) in each vertex orbit \(O\) of \(\Gamma\). Deleting a movable element in \(O\) requires a replacement in **that same orbit**. One can use the coarser degree classes without computing \(\Gamma\). Their counts in \(T\) are already fixed by the degree histograms of \(K,C\). Indeed promoting a vertex of \(K\)-degree \(d\) increments exactly the degree tail at \(d+1\), after subtracting the contribution of the new vertex.

If \(m_O>0\), fix every selected element outside \(O\). Restriction to sets containing all those fixed elements preserves the zero lower sums on the \(m_O\)-subsets of \(O\). Consequently \(|O|\ge2m_O\), by the disjoint-set observation below. The same holds for degree classes of movable positions. For \(k=1\), the degree test still applies but the one-point marginal argument does not.

For example, a bivalent marked vertex with two movable neighbors of distinct \(K\)-degrees requires two possible vertices in each class. If both have the same \(K\)-degree, the class must have size at least four. This is a quick sufficient uniqueness test whenever a required class falls short.

### Sharp support test

Fix \(U\) with \(f(U)\ne0\). Inclusion-exclusion gives
\[
\sum_{V:\,V\cap U=S} f(V)=(-1)^{k-|S|}f(U)
\quad(S\subseteq U).
\]
Only the top term survives. Thus a disjoint state exists, and at least \(2^k\) restoring sets are required. Each of the two orbits has at least \(2^{k-1}\) states.

At equality on the support of \(f\), write \(V_S\) for its sole state with intersection \(S\). Put \(W=V_\varnothing\). The same reasoning at \(W\) gives each intersection with \(W\) exactly once. The sum of the sizes of these intersections is \(k2^{k-1}\), also the sum of the sizes outside \(U\). Hence every state lies in \(U\cup W\).

For \(i\in U\), write \(V_{U\setminus\{i\}}=(U\setminus\{i\})\cup\{b_i\}\). The \(b_i\)'s are distinct by the uniqueness of the intersections with \(W\). Whenever \(i\in S\), the \((k-1)\)-subset \(V_S\setminus\{i\}\) must occur in an opposite-sign state. The intersection of that state with \(U\) can have size \(|S|-1\) or \(|S|\), and the latter has the wrong sign. Thus \(V_{S\setminus\{i\}}\) contains \(V_S\setminus\{i\}\). Descending from \(U\setminus\{i\}\) shows \(b_i\) is present whenever \(i\) is absent. This proves the states are precisely all choices of one vertex from each disjoint pair \((i,b_i)\), with the two signs distinguished by parity.

## An additional spectral obstruction at equality

Suppose the support consists of \(2^k\) states as above. Let \(A\) be the adjacency matrix of \(K\). Put \(d_i=e_i-e_{b_i}\) for the \(k\) paired differences, \(P=U\cup W\), and \(b=\mathbf1_D+\frac12\mathbf1_P\). Every vector
\[
c_\varepsilon=b+\tfrac12\sum_i\varepsilon_i d_i,
\qquad \varepsilon_i\in\{-1,1\},
\]
is the incidence vector of a restoring set. The Schur complement identity
\[
\det(tI-A_{C_T})=\det(tI-A)\left(t-c_\varepsilon^\top(tI-A)^{-1}c_\varepsilon\right)
\]
forces all \(c_\varepsilon^\top A^\ell c_\varepsilon\) to be independent of the signs by expansion at infinity. Their coefficients of \(\varepsilon_i\) and \(\varepsilon_i\varepsilon_j\) give
\[
d_i^\top A^\ell b=0,\qquad
d_i^\top A^\ell d_j=0\quad (i\ne j,\ \ell\ge0).
\]

The subspaces \(L_i=\operatorname{span}\{A^\ell d_i:\ell\ge0\}\) are mutually orthogonal by symmetry of \(A\). Each has dimension at least two. Otherwise \(Ad_i\) is a multiple of \(d_i\), so \(i,b_i\) have equal adjacency to every other vertex. Transposing them is an automorphism of \(K\) interchanging the two signs, impossible.

For \(k\ge2\), the two sign orbits have the same one-point marginals. For every vector \(h\) fixed by \(\Gamma\), the scalar \(h^\top c_\varepsilon\) is therefore constant across the full cube. In particular \(h^\top d_i=0\). Since \(A^\ell h\) is also fixed, all \(L_i\) are orthogonal to the fixed space. If \(t_\Gamma\) denotes the number of vertex orbits of \(K\), we obtain
\[
|V(K)|\ \ge\ \sum_i\dim L_i+t_\Gamma\ \ge\ 2k+t_\Gamma .
\]

This is a necessary test on the minimal support case. It uses only the fact that every restoration gives the same unrooted core, without assuming any new observations of labeled coordinates.
