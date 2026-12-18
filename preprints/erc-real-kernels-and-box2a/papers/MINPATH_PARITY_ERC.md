# Minimum-Path Parity, Fork Obstruction, and Explicit Rival Determination in General Edge Reconstruction

Research note · 17 December 2026 · Unrestricted general ERC theorem (arbitrary finite simple isolate-free graph $G$ with $m \ge 4$, arbitrary minimum degree $d \ge 1$, no connectedness or high-core hypothesis).

## 1. Definitions and Main Theorem

Let $X$ be a finite simple isolate-free graph with minimum degree $d = \delta(X) \ge 1$. Write
$$
M(X) = \{v \in V(X) : d_X(v) = d\}, \qquad L(X) = \{v \in V(X) : d_X(v) = d + 1\}.
$$
A **$(d, d+1)$-bridge path** of length $L \ge 1$ in $X$ is a simple path $u_0 - u_1 - \dots - u_L$ in $X$ such that:
- $u_0, u_L \in M(X)$ with $u_0 \ne u_L$;
- $u_i \in L(X)$ for every $1 \le i \le L - 1$.

Define the **minimum bridge-path length** of $X$ by
$$
\rho(X) := \min \{L \ge 1 : X \text{ contains a } (d, d+1)\text{-bridge path of length } L\} \in \mathbb{Z}_{\ge 1} \cup \{\infty\}
$$
(with $\min \varnothing = \infty$).

Given any $(d, d+1)$-bridge path $P = (u_0, u_1, \dots, u_\rho)$ of length $\rho \ge 3$ in $X$ with $u_\rho u_0 \notin E(X)$, let $C_{\rho+1}$ be the cycle $(u_0, u_1, \dots, u_\rho, u_0)$ (indices modulo $\rho + 1$). For each $0 \le k \le \rho$, define the **$k$-th rotated graph** $X_k(P)$ to be the graph obtained from $X$ by adding $u_\rho u_0$ and deleting $u_{k-1} u_k$ (for $k = 0$, $X_0(P) = X$; for $k = 1$, $X_1(P) = X - u_0 u_1 + u_\rho u_0$).

**Theorem (Minimum-Path Parity, Fork, and Explicit Rival Theorem).** Let $G$ and $H$ be hypothetical nonisomorphic finite simple graphs with $G$ isolate-free, $m = |E(G)| \ge 4$, $d = \delta(G) \ge 1$, and identical ordinary spanning edge decks $\mathcal{ED}(G) = \mathcal{ED}(H)$. Then $H$ is also isolate-free with $|E(H)| = m$ and $\delta(H) = d$, and:
1. **(Deck invariance and odd parity)** $\rho(G) = \rho(H) =: \rho \ge 3$ (in particular $u_\rho u_0 \notin E(G)$ for every $(d, d+1)$-bridge path $P = (u_0, \dots, u_\rho)$ of length $\rho$), and if $\rho < \infty$, then **$\rho$ is odd** ($\rho \in \{3, 5, 7, \dots\}$).
2. **(No fork at minimum length)** If $\rho < \infty$, then for every $(d, d+1)$-bridge path $P = (u_0, u_1, \dots, u_\rho)$ of length $\rho$ in $G$, there is **no** simple path $u_1 - v_2 - \dots - v_{\rho - 1} - x'$ of length $\rho - 1$ in $G$ with $v_2, \dots, v_{\rho - 1} \in L(G)$ and $x' \in M(G) \setminus \{u_0, u_\rho\}$.
3. **(Exact rotation parity and explicit unique candidate rival)** If $\rho < \infty$, then for **every** $(d, d+1)$-bridge path $P = (u_0, u_1, \dots, u_\rho)$ of length $\rho$ in $G$:
   - $G_k(P) \cong G$ for every **even** $k \in \{0, 2, 4, \dots, \rho - 1\}$;
   - $G_k(P) \cong H$ for every **odd** $k \in \{1, 3, 5, \dots, \rho\}$;
   - $|\operatorname{Aut}(H)| = |\operatorname{Aut}(G)|$.

### Immediate Corollaries

**Corollary 1 (Unconditional closure of even $\rho(G)$, forks, and $d = 1$ finite-$\rho$).** Let $G$ be any finite simple isolate-free graph with $m \ge 4$. Then $G$ is unconditionally determined up to isomorphism by $\mathcal{ED}(G)$ whenever **any** of the following holds:
- $\rho(G) \in \{1, 2\}$ (recovering independence of $M$ and the degree-$(d+1)$ minimum-neighbor bound);
- $\rho(G) < \infty$ is **even** ($\rho(G) \in \{4, 6, 8, \dots\}$);
- $3 \le \rho(G) < \infty$ and some minimum-length $(d, d+1)$-bridge path has a fork as in Part 2;
- $\rho(G) < \infty$ and $d = 1$ (if $\rho(G) \in \{1, 2\}$ this follows from Part 1; if $3 \le \rho(G) < \infty$, then $P$ is a connected path component $P_{\rho + 1}$ with $u_\rho u_0 \notin E(G)$, giving $G_1(P) \cong G$ and contradicting Part 3).

**Corollary 2 (Single-candidate reduction for all finite-$\rho$ graphs).** Let $G$ be any finite simple isolate-free graph with $m \ge 4$ and $3 \le \rho(G) < \infty$, and fix **any** $(d, d+1)$-bridge path $P = (u_0, u_1, \dots, u_{\rho(G)})$ of length $\rho(G)$ (note $u_{\rho(G)} u_0 \notin E(G)$ automatically, since otherwise $u_0 u_{\rho(G)}$ would be a $(d, d+1)$-bridge path of length $1 < \rho(G)$). Set $G_1 := G_1(P) = G - u_0 u_1 + u_{\rho(G)} u_0$. Then $G$ is edge-reconstructible **if and only if** either $G_1 \cong G$ or $\mathcal{ED}(G_1) \ne \mathcal{ED}(G)$. In particular, $G$ is immediately edge-reconstructible if $G_1 \cong G$, if $G_k(P) \not\cong G$ for any even $k \in \{0, \dots, \rho(G) - 1\}$, if $G_k(P) \not\cong G_1$ for any odd $k \in \{1, \dots, \rho(G)\}$, if $|\operatorname{Aut}(G_1)| \ne |\operatorname{Aut}(G)|$, or if $G_1$ differs from $G$ on any deck-reconstructible invariant (such as proper subgraph counts like triangles, or edge-degree-pair multiplicities).

*(This applies in particular to every connected $\{d, d+1\}$-bidegreed graph with $m \ge 4$ and $|M| \ge 2$ without citing Myrvold–Ellingham–Hoffman 1987, and to every general graph with $m \ge 4$ in which some component of $G[M \cup L]$ contains two vertices of degree $d$. In our companion finite check `verify_minpath_parity.py` on $n \le 8$, all $226$ connected non-bidegreed `MINSTAR`-filtered graphs with $\rho(G) < \infty$ are closed: $225 / 226$ directly by Corollary 1 plus $G_1 / G_2$ rotation, triangle, and edge-degree-pair checks, and $226 / 226$ by Corollary 2.)*

**Remark (Layer-1 analogue on high-minimum-degree cores).** Suppose $G$ is isolate-free with $m \ge 4$, $C = G - M \ne \varnothing$, and $\delta(C) \ge d + 2$. For any nonisomorphic rival $H$ with $\mathcal{ED}(H) = \mathcal{ED}(G)$, we have $L(G) = L(H) = \varnothing$, independent minimum sets $M_G, M_H$, $|E(C)| \ge 6 \ge 4$, common core $C_H \cong C_G =: C$ (hence $\delta(C_H) = \delta(C)$ and equal core degree histograms), and common attachment graph $A$ (as in `GENERAL_HIGH_CORE_ERC.md`, Step 1). Working with the signed measure $f$ on the **full** rival graphs $\mathcal{L}(G) \sqcup \mathcal{L}(H)$ (since $C_G \cong C_H$), every single-edge deletion inside $C$ in Steps 2–4 — including $R_3 = X_1 - u_1 u_2$ in Step 2, where $d_{R_3}(u_1) \ge \delta(C) - 1 \ge d + 1 > d$ — leaves $M$ as the exact set of degree-$\le d$ vertices and keeps $M$ and $A$ frozen on every completion in $\operatorname{supp}(f)$. Hence Steps 2–4 apply inside $C$ (with $M(C), L(C)$ replacing $M(X), L(X)$) to prove: $\rho(C) \ge 3$, and **if $\rho(C) < \infty$**, then $\rho(C)$ is odd, fork-free, and every core rotation $X_k(P)$ (retaining $M$ and $A$ fixed) satisfies $X_k(P) \cong G$ for even $k$ and $X_k(P) \cong H$ for odd $k$.

---

## 2. Proof

Assume $G$ and $H$ are nonisomorphic finite simple graphs with $G$ isolate-free, $m = |E(G)| \ge 4$, $d = \delta(G) \ge 1$, and $\mathcal{ED}(G) = \mathcal{ED}(H)$.

### Step 1. Common degree histogram and signed measure equation

The deck size gives $|E(H)| = |E(G)| = m \ge 4$, and each spanning card gives $|V(H)| = |V(G)| = n$. By Kelly's Lemma, for every $2 \le i < m$ the number of $i$-edge stars $K_{1, i}$ is determined by the edge deck; and since $m \ge 4$, a simple $m$-edge graph contains $K_{1, m}$ (i.e., $n_m = 1$) if and only if its wedge count ($K_{1, 2}$) equals $\binom{m}{2}$ (every pairwise-intersecting family of $m \ge 4$ simple edges is a star). Triangular inversion of the counts of $K_{1, i}$ ($2 \le i \le m$) recovers $n_m, \dots, n_2$; the handshake sum $\sum_j j n_j = 2m$ uniquely determines $n_1$; and $\sum_j n_j = n$ uniquely determines $n_0$. Thus $G$ and $H$ share the exact same degree histogram — in particular $n_0(H) = n_0(G) = 0$ ($H$ is isolate-free) and $\delta(H) = \delta(G) = d \ge 1$.

Fix the vertex set $V := V(G)$ of size $n$. Let $\mathcal{L}(G)$ (resp. $\mathcal{L}(H)$) be the set of labeled simple graphs on $V$ isomorphic to $G$ (resp. $H$), so $G \in \mathcal{L}(G)$, $|\mathcal{L}(G)| = n! / |\operatorname{Aut}(G)|$, and $|\mathcal{L}(H)| = n! / |\operatorname{Aut}(H)|$. Define the signed measure on labeled $m$-edge graphs on $V$:
$$
f(X) := \frac{\mathbf{1}_{\mathcal{L}(G)}(X)}{|\mathcal{L}(G)|} - \frac{\mathbf{1}_{\mathcal{L}(H)}(X)}{|\mathcal{L}(H)|}.
$$
Since $G \not\cong H$, $\operatorname{supp}(f) = \mathcal{L}(G) \sqcup \mathcal{L}(H)$, with $f(X) > 0$ on $\mathcal{L}(G)$ and $f(X) < 0$ on $\mathcal{L}(H)$. Symmetrizing $\mathcal{ED}(G) = \mathcal{ED}(H)$ over all $n!$ labelings of $V$ yields, for every labeled $(m - 1)$-edge graph $R$ on $V$,
$$
\sum_{X \supset R,\; |E(X)| = m} f(X) = 0. \tag{1}
$$

### Step 2. Proof that $\rho := \min(\rho(G), \rho(H)) \ge 3$

- **$\rho \ne 1$ ($M$ is independent in both $G$ and $H$):** Suppose $X_0 \in \operatorname{supp}(f)$ contains an edge $u_0 u_1$ with $u_0, u_1 \in M(X_0)$. In $R = X_0 - u_0 u_1$, $u_0$ and $u_1$ are the unique two vertices of degree $d - 1$. Every $X \supset R$ in $\operatorname{supp}(f)$ has minimum degree $d$, so its added edge must touch both $u_0$ and $u_1$, forcing $X = X_0$ uniquely. Equation (1) gives $f(X_0) = 0$, contradiction.
- **$\rho \ne 2$ (no degree-$(d+1)$ vertex has two degree-$d$ neighbors):** Suppose $X_0 \in \operatorname{supp}(f)$ contains a path $u_0 - u_1 - u_2$ with $u_0, u_2 \in M(X_0)$ ($u_0 \ne u_2$) and $u_1 \in L(X_0)$. By $\rho \ne 1$, $u_0 u_2 \notin E(X_0)$. Put
  $$
  X_1 := X_0 - u_0 u_1 + u_0 u_2, \qquad X_2 := X_0 - u_1 u_2 + u_0 u_2.
  $$
  Notice $X_0, X_1, X_2$ are pairwise distinct labeled graphs on $V$ (their edge sets restricted to $\{u_0, u_1, u_2\}$ are $\{u_0 u_1, u_1 u_2\}$, $\{u_1 u_2, u_0 u_2\}$, and $\{u_0 u_1, u_0 u_2\}$, respectively).
  - In $R_1 = X_0 - u_0 u_1$: $u_0$ is the unique vertex of degree $d - 1$, while $u_1$ and $u_2$ are adjacent vertices of degree $d$. Any $X \supset R_1$ in $\operatorname{supp}(f)$ must add an edge touching $u_0$ (to restore $\delta(X) = d$) and touching $\{u_1, u_2\}$ (since $M(X)$ is independent by $\rho \ne 1$). Thus $X \in \{X_0, X_1\}$, so (1) gives $f(X_0) + f(X_1) = 0$, forcing $f(X_1) = -f(X_0) \ne 0$ (hence $X_1 \in \operatorname{supp}(f)$).
  - By the exact same argument on $R_2 = X_0 - u_1 u_2$, $X \in \{X_0, X_2\}$, so (1) gives $f(X_0) + f(X_2) = 0$.
  - In $R_3 = X_1 - u_1 u_2$: $u_1$ is the unique vertex of degree $d - 1$, while $u_0$ and $u_2$ are adjacent vertices of degree $d$ (via $u_0 u_2 \in E(X_1)$). Any $X \supset R_3$ in $\operatorname{supp}(f)$ must add an edge from $u_1$ to $\{u_0, u_2\}$, giving $X \in \{X_1, X_2\}$; thus (1) gives $f(X_1) + f(X_2) = 0$.

  Together, $f(X_0) + f(X_1) = f(X_0) + f(X_2) = f(X_1) + f(X_2) = 0$ forces $f(X_0) = 0$, contradiction. Hence $\rho \ge 3$.

### Step 3. The Forced-Rotation Lemma at minimum length $\rho$

Assume $\rho := \min(\rho(G), \rho(H)) < \infty$ (so $\rho \ge 3$ by Step 2).

**Lemma (Forced Rotation).** Let $X_0 \in \operatorname{supp}(f)$ contain a $(d, d+1)$-bridge path $P_0 = (u_0, u_1, \dots, u_\rho)$ of length $\rho$. Then:
1. $u_\rho u_0 \notin E(X_0)$, and the graph $X_1 := X_0 - u_0 u_1 + u_\rho u_0$ is distinct from $X_0$ and satisfies
   $$
   f(X_0) + f(X_1) = 0 \qquad (\text{hence } f(X_1) = -f(X_0) \ne 0 \text{ and } X_1 \in \operatorname{supp}(f));
   $$
2. $X_1$ contains the $(d, d+1)$-bridge path $P_1 = (u_1, u_2, \dots, u_\rho, u_0)$ of length $\rho$;
3. There is **no** simple path $Q = (u_1, v_2, \dots, v_{\rho - 1}, x')$ of length $\rho - 1$ in $X_0$ with $v_2, \dots, v_{\rho - 1} \in L(X_0)$ and $x' \in M(X_0) \setminus \{u_0, u_\rho\}$.

*Proof of Lemma.* Since $u_0, u_\rho \in M(X_0)$ and $M(X_0)$ is independent (Step 2), $u_\rho u_0 \notin E(X_0)$. Since $u_1 \ne u_\rho$ (as $\rho \ge 3$), $X_1 \ne X_0$.

Set $R = X_0 - u_0 u_1$. In $R$, $d_R(u_0) = d - 1$, $d_R(u_1) = d$, and every other vertex retains its $X_0$-degree ($\ge d$). Thus $u_0$ is the **unique** vertex of degree $d - 1$ in $R$. Consider any completion $X = R + e'$ in $\operatorname{supp}(f)$ with $X \ne X_0$ (so $e' \ne u_0 u_1$):
- Since $\delta(X) = d$, $e'$ must be incident to $u_0$, so $e' = u_0 z$ for some $z \notin \{u_0, u_1\}$ with $u_0 z \notin E(X_0)$.
- Comparing the degree histograms of $X$ and $X_0$ (which agree since $X, X_0 \in \operatorname{supp}(f)$): $d_X(u_0) = d = d_{X_0}(u_0)$, $d_X(u_1) = d = d_{X_0}(u_1) - 1$, $d_X(z) = d_{X_0}(z) + 1$, and all other degrees are unchanged. Thus the degree multiset changes by $\{d + 1, d_{X_0}(z)\} \mapsto \{d, d_{X_0}(z) + 1\}$, forcing $d_{X_0}(z) = d$, i.e., $z \in M(X_0) \setminus \{u_0\}$.
- Suppose $z \ne u_\rho$. Because $u_1, \dots, u_{\rho - 1} \in L(X_0)$ have $X_0$-degree $d + 1 > d = d_{X_0}(z)$, we have $z \notin \{u_1, u_2, \dots, u_\rho\}$. Hence replacing $u_0 u_1$ by $u_0 z$ leaves all edges of the subpath $u_1 - u_2 - \dots - u_\rho$ intact, sets $d_X(u_1) = d$, and leaves $d_X(u_2) = \dots = d_X(u_{\rho - 1}) = d + 1$ and $d_X(u_\rho) = d$ unchanged. Since $u_1 \ne u_\rho$ and $P_0$ is simple, $u_1 - u_2 - \dots - u_\rho$ is a $(d, d+1)$-bridge path of length $\rho - 1 < \rho$ in $X \in \operatorname{supp}(f)$, contradicting $\rho = \min(\rho(G), \rho(H)) \le \rho(X)$.

Therefore $z = u_\rho$ is the **only** possible value for $z$, i.e., every completion $X \supset R$ in $\operatorname{supp}(f)$ lies in $\{X_0, X_1\}$. Applying (1) to $R$ gives $f(X_0) + f(X_1) = 0$, proving Claim 1 (and hence $X_1 \in \operatorname{supp}(f)$).

For Claim 2: in $X_1 = X_0 - u_0 u_1 + u_\rho u_0$, the vertices $u_0, u_1, \dots, u_\rho$ are pairwise distinct, all edges of $u_1 - u_2 - \dots - u_\rho - u_0$ lie in $E(X_1)$, $d_{X_1}(u_1) = d_{X_1}(u_0) = d$, and $d_{X_1}(u_2) = \dots = d_{X_1}(u_{\rho - 1}) = d_{X_1}(u_\rho) = d + 1$; thus $P_1 = (u_1, \dots, u_\rho, u_0)$ is a $(d, d+1)$-bridge path of length $\rho$ in $X_1$.

For Claim 3: suppose such a simple path $Q = (u_1, v_2, \dots, v_{\rho - 1}, x')$ exists in $X_0$, with $v_2, \dots, v_{\rho - 1} \in L(X_0)$ and $x' \in M(X_0) \setminus \{u_0, u_\rho\}$. Since $u_0, u_\rho \in M(X_0)$ whereas $u_1, v_2, \dots, v_{\rho - 1} \in L(X_0)$ and $x' \notin \{u_0, u_\rho\}$, neither $u_0$ nor $u_\rho$ lies on $Q$ (in particular, $u_0 u_1$ is not an edge of $Q$, and $u_\rho u_0$ is disjoint from $V(Q)$). Moreover, $v_i \ne u_1$ for $2 \le i \le \rho - 1$ because $Q$ is simple, and $x' \ne u_1$ since $x' \in M(X_0)$ and $u_1 \in L(X_0)$. Thus in $X_1 = X_0 - u_0 u_1 + u_\rho u_0 \in \operatorname{supp}(f)$, all edges of $Q$ remain intact, $d_{X_1}(u_1) = d$, $d_{X_1}(x') = d$, and $d_{X_1}(v_i) = d + 1$ for $2 \le i \le \rho - 1$. Hence $Q$ is a $(d, d+1)$-bridge path of length $\rho - 1 < \rho$ in $X_1 \in \operatorname{supp}(f)$, contradicting the minimality of $\rho$. $\square$

### Step 4. Proof of Parts 1, 2, and 3

- **$\rho(G) = \rho(H)$:** If $\rho(G) = \rho(H) = \infty$, this holds trivially. Otherwise $\rho = \min(\rho(G), \rho(H)) < \infty$. Choose $X_0 \in \operatorname{supp}(f)$ achieving a $(d, d+1)$-bridge path $P_0$ of length $\rho$. By Claims 1 and 2 of the Forced-Rotation Lemma, $X_1 \in \operatorname{supp}(f)$ has opposite sign to $X_0$ (so $\{X_0, X_1\}$ contains one labeled copy of $G$ and one labeled copy of $H$) and also contains a $(d, d+1)$-bridge path $P_1$ of length $\rho$. Hence $\rho(G) \le \rho$ and $\rho(H) \le \rho$, forcing $\rho(G) = \rho(H) = \rho$.

- **Part 2 (No fork):** Immediate from $\rho(G) = \rho$ and Claim 3 of the Forced-Rotation Lemma applied to $X_0 = G \in \mathcal{L}(G)$.

- **Part 1 (Odd parity) and Part 3 (Rotations & $|\operatorname{Aut}(H)| = |\operatorname{Aut}(G)|$):** Take $X_0 := G \in \mathcal{L}(G)$ (so $f(X_0) = 1 / |\mathcal{L}(G)| > 0$) and any $(d, d+1)$-bridge path $P_0 = (u_0, u_1, \dots, u_\rho)$ of length $\rho$ in $G$. By Claim 1 of the Lemma, $u_\rho u_0 \notin E(G)$; write $C_{\rho + 1} = (u_0, u_1, \dots, u_\rho, u_0)$ (indices modulo $\rho + 1$) and $E_{\text{ext}} := E(G) \setminus E(P_0)$, so $E(G) = E_{\text{ext}} \sqcup (E(C_{\rho + 1}) \setminus \{u_\rho u_0\})$.

  Applying Claims 1 and 2 of the Forced-Rotation Lemma inductively for $k = 0, 1, \dots, \rho$ produces a sequence $X_0, X_1, \dots, X_{\rho + 1} \in \operatorname{supp}(f)$ with $(d, d+1)$-bridge paths $P_k = (u_k, u_{k+1}, \dots, u_{k - 1})$ of length $\rho$, where
  $$
  E(X_k) = E_{\text{ext}} \sqcup \big(E(C_{\rho + 1}) \setminus \{u_{k - 1} u_k\}\big) \qquad (0 \le k \le \rho + 1)
  $$
  and
  $$
  f(X_k) = (-1)^k f(X_0) \qquad (0 \le k \le \rho + 1).
  $$
  Observe that for $0 \le k \le \rho$, $X_k$ is identically the $k$-th rotated graph $G_k(P_0)$, and at $k = \rho + 1$, $u_\rho u_{\rho + 1} = u_\rho u_0$ (modulo $\rho + 1$), so **$X_{\rho + 1} = X_0$** as labeled graphs! Therefore
  $$
  f(X_0) = f(X_{\rho + 1}) = (-1)^{\rho + 1} f(X_0).
  $$
  Since $f(X_0) > 0$, we must have $(-1)^{\rho + 1} = +1$, so $\rho + 1$ is even, i.e., **$\rho$ is odd**.

  Finally, for every $0 \le k \le \rho$:
  - if $k$ is even, $f(X_k) = +f(X_0) > 0$, so $X_k = G_k(P_0) \in \mathcal{L}(G)$, i.e., $G_k(P_0) \cong G$;
  - if $k$ is odd, $f(X_k) = -f(X_0) < 0$, so $X_k = G_k(P_0) \in \mathcal{L}(H)$, i.e., $G_k(P_0) \cong H$.
  Moreover, at $k = 1$, $1 / |\mathcal{L}(H)| = |f(X_1)| = |f(X_0)| = 1 / |\mathcal{L}(G)|$, giving $|\mathcal{L}(H)| = |\mathcal{L}(G)|$ and hence $|\operatorname{Aut}(H)| = |\operatorname{Aut}(G)|$. This completes the proof. $\blacksquare$
