# A single interior cut with a gap in the residual degrees

**Proposition.** Let \(C\) be a finite connected simple graph of minimum degree at least two. Write \(B\) for the vertices of degree two in \(C\), and \(H=C-B\) for the induced graph on the other vertices. Suppose \(B\) is independent and no two degrees occurring in \(H\) are consecutive. Include zero in this test.

Attach a single leaf to \(v\in B\). Then the ordinary spanning edge deck determines the resulting graph. This covers every regular \(H\), including an edgeless one, without bounding the number of bivalent vertices or the symmetry group.

## Choosing the card

There are at least four edges. A rival has no isolate because some card has none. Exactly one card contains an isolate and it contains just one. Thus the rival also has a unique leaf and gives the same core \(C\) by stripping that leaf.

By [elementary counting](Shadow.md) both possible marks have degree two in \(C\) and the same deleted graph \(C-v\) up to isomorphism. Their two neighbors have the same multiset of degrees in \(C\). Indeed for each \(d\) subtract the number of vertices of degree at least \(d\) in \(C-v\) from that number in \(C\), and subtract \(\mathbf1_{2\ge d}\) for the removed mark. The result counts its neighbors of degree exactly \(d\).

Write \(x\) for the new leaf, and \(p,q\) for the two neighbors of \(v\) in \(C\), ordered by \(\deg_C(p)\le\deg_C(q)\). Both are in \(H\). On deleting an edge incident to \(p\) other than \(pv\), **if the leaf is identified as \(x\)** in the opposite completion, the repair must touch \(p\). Indeed \(v\) retains its full degree three so the marked neighbor pair remains \(p,q\). The degree of \(p\) after deletion is strictly below the least allowed on the pair.

## When \(p\) has a neighbor in \(H\)

Delete \(ph\) with \(h\in H\). The card has exactly one leaf \(x\) and no isolate, since \(p,h\) had degree at least three. A completion with one leaf must keep \(x\) as its leaf. Thus it adds an edge \(pt\). In the new core let \(B',H'\) correspond to \(B,H\). The cores are isomorphic, so \(|B'|=|B|\), \(B'\) is independent and the degree sets in \(H,H'\) coincide.

If \(B'=B\), then \(t\ne h\) leaves \(h\) with degree \(\deg_H(h)-1\) in \(H'\), impossible by the gap.

Otherwise only \(h\) can have entered \(B'\). Exactly one old bivalent \(y\) leaves \(B\), requiring \(t=y\). Thus \(H'\) has replaced \(h\) by \(y\). The two induced graphs agree on the common vertices. For any common vertex \(i\ne p\), its degree changes by
\[
\mathbf1_{\{i,y\}\text{ is a card edge}}-
\mathbf1_{\{i,h\}\text{ is a card edge}} .
\]
The gap forces this difference to be zero. Both \(py\) and \(ph\) are absent in the card, since each is a proposed restoration. Also \(h\) and \(y\) are both nonadjacent in the card to every vertex of \(B\cap B'\), by independence on the corresponding side, and neither is adjacent to \(x\). Hence transposing \(h,y\) is a card automorphism taking one restoration to the other. The parents are isomorphic.

## When \(p\) is isolated in \(H\)

Here zero occurs in \(H\), so degree one does not. Every neighbor of \(p\) lies in \(B\). Choose \(y\ne v\) among these neighbors and let \(s\) be the other neighbor of \(y\). If possible choose \(s\ne q\). Delete \(py\). The card has two leaves \(x,y\) attached to \(v,s\) respectively, and no isolate. A completion with one leaf retains one of these two and attaches the other to a vertex of degree at least two. If \(x\) is retained, the earlier observation forces the original repair \(py\).

Suppose instead \(y\) is retained. Then \(s\) is the new mark and must have degree three on the card. Its degree in \(C\) is also three. If all other bivalent neighbors of \(p\) lead to \(q\), then \(s=q\), whose degree is at least \(\deg_C(p)\ge3\). Equality forces both degrees to be three and their three neighbors identical. Connectedness gives \(C=K_{2,3}\), where the bivalents are equivalent.

It remains to consider \(s\ne q\). The completion adds an edge from \(x\), leaving \(x\) bivalent in the new core and \(y\) outside it. The old mark \(v\) still has neighbors \(x,p,q\), and \(q\) still has degree at least three. Thus \(v,q\) belong to \(H'\).

* If \(p\) is now bivalent, then \(v\) has exactly one neighbor in \(H'\), namely \(q\). This is impossible.
* If \(p\) still belongs to \(H'\), then \(v,y\) have left the bivalent set and \(s,x\) have entered. No other old vertex of \(H\) can become bivalent, since only \(p\) lost an edge besides the change at \(s\). The equality \(|B'|=|B|\) forces all other old bivalents to stay bivalent. Thus \(p\), originally adjacent only to bivalents, has exactly one neighbor in \(H'\), namely \(v\). A possible new neighbor \(x\) is bivalent. This is again impossible.

Every case gives uniqueness.

## Local version for a nonisolated neighbor

The first case has a weaker sufficient condition. Choose \(p\) as above and an edge \(ph\) of \(H\). It suffices that \(\deg_H(h)-1\) is absent in \(H\) and, **only if** \(\deg_C(h)=3\), that \(\deg_H(i)-1\) is absent for every \(i\in N_H(h)\setminus\{p\}\).

The first condition handles unchanged \(B\). A switch implies \(\deg_C(h)=3\) and forces every other \(H\)-neighbor of \(h\) still to be a neighbor of \(y\), by the second condition. In the card \(h,y\) both have degree two. Neither touches \(p\), the leaf, or a common bivalent. They may be adjacent to each other, in which case that adjacency contributes equally to both degrees. The inclusion of their remaining neighborhoods is therefore equality. The same transposition finishes the proof.

The local version also works when \(p\) is the larger-degree marked neighbor and the two marked-neighbor degrees differ by at least two. For a deletion at \(p\) also touching \(q\), both endpoints are forced by the total degree drop on the pair. Otherwise the degree of \(p\) after the cut is neither of the permitted degrees at the marked pair, so \(p\) must again be repaired.
