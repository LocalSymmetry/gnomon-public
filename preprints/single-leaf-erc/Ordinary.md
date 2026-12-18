# Isolated ordinary marks and three forced exchanges

Retain the [single-leaf setup](Shadow.md), with \(C\) connected of minimum degree at least two. Let \(B\) be all bivalent vertices of \(C\) and \(H=C-B\). An ordinary vertex means a vertex of \(H\).

**Proposition.** If the leaf is attached at an ordinary vertex \(v\) isolated in \(H\), the ordinary edge deck determines the resulting graph. No degree gap or independence of \(B\) is required.

**Corollary.** With \(B\) independent and no consecutive degree values in \(H\), the edge deck determines the graph obtained by placing a single leaf anywhere in \(C\). For bivalent marks see [Gap.md](Gap.md). The ordinary mark with a neighbor in \(H\) is handled at the end of this note.

## Moving the mark

Assume nonisomorphic rivals have identical edge decks. In any card obtained from either rival, there must be an edge whose addition gives a copy of the opposite rival. This remains true after any relabeling. By the isolate card and the [vertex-deletion observation](Shadow.md) both have the same core \(C\), the same mark degree \(r\ge3\) in the core, and the same multiset of core degrees at the neighbors of the mark. In particular every placement of the mark in either rival has all neighbors bivalent in the core.

Call the leaf \(x\). Choose a bivalent neighbor \(a\) of the current mark \(v\), and write \(s\) for its other neighbor. Delete \(va\). The two leaves are \(x,a\), with no isolate. If \(x\) is retained, the center \(v\) must regain its full parent degree \(r+1\), forcing the original restoration \(va\). Thus the opposite completion retains \(a\) as leaf at \(s\) and adds \(xt\). The endpoint \(t\) must have residual degree \(r\) by the degree histogram. It differs from \(v\), since \(xv\) is present. The new mark \(s\) had degree \(r\) if \(s=t\) and \(r+1\) otherwise.

In passing to the new core, the old bivalent \(a\) is replaced by the new bivalent \(x\), now on the path \(v,x,t\). The ordinary vertex set and all edges of \(H\) stay unchanged. Among those vertices only \(s\) and \(t\) can have changed core degrees. If distinct, the former went from \(r+1\) to \(r\) and the latter from \(r\) to \(r+1\).

Consequently every ordinary vertex can be reached by moving the mark. Follow a simple path from the original mark to a chosen ordinary target. At each step its first edge must lead to a bivalent vertex since the current mark has only bivalent neighbors. The next vertex must be ordinary by the preceding calculation and becomes the next mark. The remaining suffix is untouched. The argument would already give a contradiction if a step failed one of these conditions.

Hence \(H\) has no edges, and all its vertices have core degrees in \(\{r,r+1\}\), since degrees outside this set could never change or become marked. Every bivalent vertex also has two ordinary neighbors. Indeed a path from an ordinary vertex into a chain of at least two consecutive bivalents would fail the same transfer after reaching that ordinary vertex. Equivalently, transfer along the path up to the last ordinary vertex before the chain leaves its first two bivalents untouched. Connectedness excludes a separate bivalent component.

## Three forced exchanges

In the starting parent there is an unmarked ordinary vertex \(i\) of degree \(r\). The first transfer above requires precisely such a \(t\ne v\) on the card deleting \(va\).

Consider any state isomorphic to either rival, any unmarked ordinary vertex \(i\) of degree \(r\), its current leaf \(x\), and any bivalent neighbor \(a\) of \(i\). Delete \(ia\). The two leaves are \(x,a\). **Every opposite repair must restore the degree of \(i\).**

* If \(r\ge4\), the residual degree \(r-1\) is at least three and below every ordinary degree in either parent.
* If \(r=3\), leaving \(i\) at degree two would make it bivalent in the new core. It has two remaining bivalent neighbors, neither of which is a leaf of the card. Only one can be promoted by the new edge from a leaf. The resulting adjacent bivalents contradict the independence established above.

Thus the only possible opposite repair is \(ix\). It replaces the leaf \(x\) by \(a\) and leaves \(i\) an unmarked ordinary vertex of degree \(r\). In fact \(i\) touches neither of the two leaves on the card, and the retained leaf \(a\) is attached elsewhere.

Fix two different bivalent neighbors \(a,b\) of \(i\) in the starting parent. The following three steps are now forced, keeping all labels throughout.

| Step | Edge deleted | Opposite repair | New leaf |
|---|---|---|---|
| 1 | \(ia\) | \(ix\) | \(a\) |
| 2 | \(ib\) | \(ia\) | \(b\) |
| 3 | \(ix\) | \(ib\) | \(x\) |

After step 1, \(b\) is still bivalent. After step 2, \(x\) is still bivalent. The third step gives the original labeled parent exactly. Three switches of rival type must give the opposite isomorphism type, a contradiction.

## Ordinary marks with an edge in \(H\)

Now assume \(B\) independent and no consecutive degrees in \(H\). For an ordinary mark \(v\) with \(vh\in E(H)\), delete \(vh\). The unique leaf identifies \(v\), which must regain its degree \(r+1\). The proof for the nonisolated case of [Gap.md](Gap.md) applies with \(p=v\). More explicitly, if no bivalent status changes, any different target leaves \(h\) with a forbidden decrease by one of its \(H\)-degree. Otherwise \(h\) becomes bivalent and a former bivalent \(y\) takes its place in the induced graph. On every common vertex other than \(v\), the change in induced degree is the difference of its two incidences to \(y,h\) on the card. The gap forces equality. Neither \(y\) nor \(h\) touches the leaf or \(v\) on the card, and independence on the respective sides excludes adjacency to common bivalents. Thus exchanging \(h,y\) is a card automorphism identifying the two repairs. This proves the corollary. The same local degree test of [Gap.md](Gap.md) holds with \(p=v\).
