# Arbitrary-$\mu_3$ Seven-Site Mobility, Endpoint Balance, Exchange-System Growth, and Complete Unconditional Closure of Regime 1 in the Edge Reconstruction Conjecture

Research note · 18 December 2026 · Complete, 100% computer-free, parameter-free closure of **ALL of Regime 1** of the Edge Reconstruction Conjecture — proving that **every connected finite simple graph $G$ with $m \ge 4$ edges whose vertex degrees all lie in $\{\delta, \delta + 1\}$ (for any integer $\delta \ge 1$, any minimum-vertex count $q$, any bridge length $\rho$, and any bridge multiplicity $\mu$)** is unconditionally edge-reconstructible!

Executing earlier (`xhigh`) Round 6 Priority 1B (Paper #23), built directly on the companion Paper #22 (`REGIME1_DISJOINT_BRIDGES_AND_CDIST_ERC.md`) and the established Regime 1 foundation (`MINPATH_PARITY_ERC.md`, `STAR_FIBER_ERC.md`, `PARTIAL_PURE_AND_BIDEGREED_ERC.md`, `RECTANGULAR_MINBRIDGE_FIBERS_ERC.md`, `GLOBAL_CONTRACTION_AND_GENERAL_WALLS_ERC.md`, `TWO_PATH_EXCHANGE_ERC.md`). Every proof below is completely self-contained and computer-free; independent finite rational/$\mathbb{F}_p$/Z3 audits are documented in §4 (`exp46_multibridge_master_audit.py` and `exp47_exchange_system_growth.py`).

**Summary of the four main results:**
1. **Theorem 1 (Arbitrary-$\mu_3$ Disjoint $(3, 4)$-Path Exchange, Zero-Circularity Exterior Exclusion in `(MASTER)`, Seven-Site $BKG(7, 3)$ Mobility, and General Directional Uniqueness):** Extends `TWO_PATH_EXCHANGE_ERC.md` Theorem 4 from $\mu_3 = 1$ to **arbitrary $\mu_3 \ge 1$** for every isolated minimizing contact $(X, P, a, c_0)$ ($a \in V(P)$, $c_0 \in I_{\mathrm{iso}}(X)$). All exterior completions in the $315$ nine-vertex `(MASTER)` cards vanish unconditionally using **only** the weak bridge-to-bridge bound $\operatorname{dist}_X(V(P), V(Q)) \ge D_* + 1$ of Paper #22, Lemma 3.A (avoiding the flawed $D_* + 2$ argument at $D_* = 3$ in Design Note (Round 6) §II.2, which is independently repaired in Paper #22, Theorem 3.3), with strict zero-circularity ordering (`Z''` exterior exclusion $\to$ $z_2 \ne c_2$ $\to$ $R_1 \subseteq H_{\mathrm{ext}} - (V_0 \setminus \{c_1\})$ and $i_0 = 0$ $\to$ full `(MASTER)` exterior exclusion $\to$ $BKG(7, 3)$ rigidity $\to$ General Directional Uniqueness).
2. **Theorem 2 (Arbitrary-$\mu_3$ Endpoint-Balance Lemma):** For every $X \in \operatorname{supp}(\tilde{f})$ and every shortest $3$-bridge $P = (x_0, x_1, x_2, x_3)$ of $X$, the four vertices of $P$ have identical isolated minimizing contact counts: $m_X(x_0) = m_X(x_1) = m_X(x_2) = m_X(x_3)$. Proved via fixed-vertex $A_4$-permuted `(SPS)` invariance of the isomorphism invariant $\Psi(X) := \sum_{p \in \partial U_{\mathrm{br}}(X)} m_X(p)$ in the two-orbit ERC rival kernel, completely bypassing complement-automorphism classification.
3. **Theorem 3 (Exchange-System Growth Closure):** Turns the $20{,}160$-state $BKG(7, 3)$ local survivor from an apparent obstruction into an engine of unbounded global growth: maintaining an $h$-stage exchange system $(U_h, B_h, (s_j, R_j)_{j=1}^h, H_h, \mathcal{Q}_{\mathrm{ext}}, \mathcal{S}_h, T_h)$ of size $|V_{\mathrm{sys}}(h)| = 4 + 5h$ ($|U_h| = 4 + 4h$) governed by **Pairwise Mobility `(M1)`** and **Mark-to-Unused-Minimum Separation `(M2)`**, the inequality $4 + 4h > h$ produces an unused mobile vertex $u \in U_h \setminus \{s_1, \dots, s_h\}$ whose forced contact (via Theorem 2) and forced disjoint $4$-path (via Theorem 1 and General Directional Uniqueness at the $D_* = 3$ boundary) strictly extends the system to stage $h + 1$, contradicting the finiteness of $V(G)$.
4. **Theorem 4 (Complete Unconditional Closure of Regime 1):** Every connected finite simple graph $G$ with $m \ge 4$ edges whose vertex degrees all belong to $\{\delta, \delta + 1\}$ ($\delta \ge 1$) is unconditionally determined up to isomorphism by its edge deck $\mathcal{ED}(G)$.

---

## 1. Standing Setup and Companion Interface

### 1.1. Regime 1 rival setup at $\rho = 3$

Let $G$ be a connected $\{\delta, \delta + 1\}$-bidegreed finite simple graph on a finite vertex set $V$ with $\delta = \delta(G) \ge 2$, $M(G) := V_\delta(G) \ne \varnothing$, $L(G) := V_{\delta + 1}(G) \ne \varnothing$, $q := |M(G)|$, and $m := |E(G)| \ge 4$. Suppose for contradiction that $G$ admits a nonisomorphic edge-deck rival $H$ ($\mathcal{ED}(H) = \mathcal{ED}(G)$, $H \not\cong G$), and write
$$
f_{G, H}(X) := \frac{\mathbf{1}_{\mathcal{L}(G)}(X)}{|\mathcal{L}(G)|} - \frac{\mathbf{1}_{\mathcal{L}(H)}(X)}{|\mathcal{L}(H)|}
$$
for the signed rival measure on labeled simple $m$-edge graphs $\mathcal{G}_m(V)$ on $V$, satisfying edge-deck annihilation `(ED)`: $\sum_{e \in \binom{V}{2} \setminus E(Z)} f_{G, H}(Z + e) = 0$ for every $Z \in \mathcal{G}_{m - 1}(V)$.

By the established Regime 1 foundation (`MINPATH_PARITY_ERC.md` Theorem & Cor. 1; `PARTIAL_PURE_AND_BIDEGREED_ERC.md` Theorem B; `RECTANGULAR_MINBRIDGE_FIBERS_ERC.md` §1 & Theorems 1–2; `GLOBAL_CONTRACTION_AND_GENERAL_WALLS_ERC.md` Theorems 1 & 3.1; `TWO_PATH_EXCHANGE_ERC.md` Theorem 1 & Lemma 3.1):
- Every $X \in \operatorname{supp}(f_{G, H}) = \mathcal{L}(G) \sqcup \mathcal{L}(H)$ is connected, $\{\delta, \delta + 1\}$-bidegreed with $|M(X)| = q \ge \delta + 1 \ge 3$, independent $M(X)$, common minimum $(\delta, \delta + 1)$-bridge length **$\rho(X) = 3$** (every even $\rho$, $\rho \in \{1, 2\}$, and every odd $\rho \ge 5$ is already closed), and global girth **$\operatorname{girth}(X) \ge 5$**;
- $|\operatorname{Aut}(H)| = |\operatorname{Aut}(G)|$, so $|\mathcal{L}(H)| = |\mathcal{L}(G)|$, and the normalized measure
  $$
  \tilde{f}(X) := |\mathcal{L}(G)|\, f_{G, H}(X) \in \{-1, 0, +1\}
  $$
  satisfies $\tilde{f}(X) = +1 \iff X \cong G$ and $\tilde{f}(X) = -1 \iff X \cong H$;
- Both $G$ and $H$ have the exact same positive number of unoriented shortest $3$-bridges:
  $$
  \mu_3 := \mu_3(G) = \mu_3(H) \ge 1;
  $$
- For every $X \in \operatorname{supp}(\tilde{f})$ and every shortest $3$-bridge $P = (x_0, x_1, x_2, x_3)$ of $X$, $P$ is induced (no chords in $X$), $k := \delta - 1 \ge 1$, the complement $K_P := X - V(P)$ has boundary set $W_P := V_\delta(K_P) = A(P) \sqcup T_P$ where $A(P) := \bigsqcup_{i=0}^3 B_i(P)$ ($B_i(P) := N_X(x_i) \setminus V(P) \subset L(X)$ are pairwise disjoint $k$-subsets) and $T_P := M(X) \setminus \{x_0, x_3\}$ ($|T_P| = q - 2 \ge k$), and $E(K_P[W_P]) = \varnothing$;
- **Fixed-vertex Short-Path Interior Surgery `(5)`** (`TWO_PATH_EXCHANGE_ERC.md` Theorem 1.2): for every $X \in \operatorname{supp}(\tilde{f})$, every shortest $3$-bridge $P = (x_0, x_1, x_2, x_3)$ of $X$, and every permutation $\sigma \in S_4$, setting $P_\sigma := (x_{\sigma(0)}, x_{\sigma(1)}, x_{\sigma(2)}, x_{\sigma(3)})$,
  $$
  \tilde{f}\big((X - E(P)) + P_\sigma\big) = \operatorname{sgn}(\sigma)\, \tilde{f}(X). \tag{SPS-4}
  $$
  *(Contrapositively, for any $(m - 3)$-edge graph $H'$ in which a $4$-subset $S = \{x_0, x_1, x_2, x_3\}$ is independent with every $x_i$ of degree $k = \delta - 1$ in $H'$, if $\tilde{f}(H' + P_\sigma) = 0$ for one $\sigma \in S_4$, then $\tilde{f}(H' + P_\tau) = 0$ for all $\tau \in S_4$, since any supported permutation would force every permutation supported via `(SPS-4)`.)*

Write $\mathcal{B}_3(X)$ for the set of unoriented shortest $3$-bridges of $X$ ($|\mathcal{B}_3(X)| = \mu_3$), $\mathscr{M} := \{(X, P) : X \in \operatorname{supp}(\tilde{f}),\, P \in \mathcal{B}_3(X)\}$, and define the **global minimum active boundary distance**
$$
D_* := \min\Big\{\operatorname{dist}_{K_P}(u, v) : (X, P) \in \mathscr{M},\; u \in A(P),\; v \in W_P \setminus \{u\},\; \operatorname{dist}_{K_P}(u, v) < \infty\Big\}. \tag{1}
$$

### 1.2. Exact interface imported from companion Paper #22 (`REGIME1_DISJOINT_BRIDGES_AND_CDIST_ERC.md`)

For any hypothetical connected $\{\delta, \delta + 1\}$-bidegreed ERC rival pair $(G, H)$ as above ($\delta \ge 2$, $q \ge \delta + 1$, $\rho = 3$, $\mu_3 \ge 1$), Paper #22 establishes the following four properties:

- **(A1) Complete distance-$2$ exclusion and pairwise-disjoint bridges (Paper #22, Theorem 2):** For every $(X, P) \in \mathscr{M}$, $C_{\mathrm{dist}}(K_P) = \varnothing$ (i.e., $\operatorname{dist}_{K_P}(a, b) \ge 3$ for all distinct $a, b \in W_P$; in particular **$D_* \ge 3$**). Furthermore, for every $X \in \operatorname{supp}(\tilde{f})$, all $\mu_3$ shortest $3$-bridges in $\mathcal{B}_3(X)$ are **pairwise vertex-disjoint**.
  Accordingly, for every $X \in \operatorname{supp}(\tilde{f})$, we define the canonical partition of $M(X)$:
  $$
  U_{\mathrm{br}}(X) := \bigsqcup_{P \in \mathcal{B}_3(X)} V(P), \qquad \partial U_{\mathrm{br}}(X) := U_{\mathrm{br}}(X) \cap M(X), \qquad I_{\mathrm{iso}}(X) := M(X) \setminus \partial U_{\mathrm{br}}(X),
  $$
  calling elements of $I_{\mathrm{iso}}(X)$ the **isolated minimum vertices** of $X$ (equivalently, vertices of degree $0$ in the shortest-bridge endpoint graph $J_X$).
- **(A2) Occupied-Any Separation (Paper #22, Theorem 3.1):** For every $(X, P) \in \mathscr{M}$ and all distinct $u, v \in W_P$ with at least one of $u, v$ in $A(P)$,
  $$
  \operatorname{dist}_{K_P}(u, v) \ge D_* \ge 3.
  $$
  This has two immediate consequences used throughout Paper #23:
  - **(A2a — Same-bridge exterior separation):** For any $P \in \mathcal{B}_3(X)$ and any two distinct vertices $p, p' \in V(P)$, every path in $X - E(P)$ from $p$ to $p'$ whose internal vertices lie outside $V(P)$ has length $\ge D_* + 2$. *(Proof: Since $P$ is induced and the path avoids $E(P)$, it has length $\ge 2$ and hence the form $(p, u, \dots, v, p')$ with $u \in B_i(P), v \in B_j(P)$ ($i \ne j$); disjointness of $B_i(P)$ and $B_j(P)$ forces $u \ne v$, so $(u, \dots, v) \subseteq K_P$ has length $\ge D_*$ by `(A2)`.)*
  - **(A2b — Bridge-to-minimum separation):** For any $P \in \mathcal{B}_3(X)$, any $p \in V(P)$, and any $t \in T_P = M(X) \setminus \partial P$, $\operatorname{dist}_X(p, t) \ge D_* + 1$. *(Proof: Along a shortest $p$–$t$ path in $X$, let $p' \in V(P)$ be the last vertex in $V(P)$, followed by $u \in A(P)$; since $t \in T_P$ is disjoint from $A(P)$, $u \ne t$ and the suffix $(u, \dots, t) \subseteq K_P$ has length $\ge D_*$ by `(A2)`.)*
- **(A3) Unconditional Bridge-to-Bridge Separation (Paper #22, Lemma 3.A; strengthened unconditionally to $\ge D_* + 2$ in Paper #22, Theorem 3.3):** For every $X \in \operatorname{supp}(\tilde{f})$ and every pair of distinct shortest $3$-bridges $P, Q \in \mathcal{B}_3(X)$,
  $$
  \operatorname{dist}_X\big(V(P),\, V(Q)\big) \ge D_* + 1 \qquad (\text{unconditionally for all } D_* \ge 3).
  $$
  *(Remark on the $D_* = 3$ correction relative to Design Note (Round 6) §II.2: earlier §II.2 asserted $\operatorname{dist}_X(V(P), V(Q)) \ge D_* + 2$ via a flawed claim that switching an endpoint edge $vy$ of $Q$ to $vx_0$ destroys $Q$; in fact $v$ retains degree $\delta$ in $X - vy + vx_0$, so $Q$ survives when $vy \notin E(Q)$. While Paper #22, Theorem 3.3 independently repairs $\operatorname{dist}_X(V(P), V(Q)) \ge D_* + 2$ for all $D_* \ge 3$ by a different route, every proof in the present manuscript relies strictly on the weaker unconditional bound $\ge D_* + 1$ of Paper #22, Lemma 3.A and never invokes $\operatorname{dist}_X(V(P), V(Q)) \ge D_* + 2$.)*
- **(A4) Universal No-Teleportation & Isolated Minimizing Witness (Paper #22, Theorems 3.2 and 3.4(a)):** For **every** minimizing witness $(X, P) \in \mathscr{M}$, $u \in A(P)$, $v \in T_P$ with $\operatorname{dist}_{K_P}(u, v) = D_*$ and first edge $vy$ on a shortest $v$–$u$ path in $K_P$, the replacement set
  $$
  R_y(X, P, v) := \big\{t \in T_P \setminus \{v\} : \operatorname{dist}_{K_P - vy}(y, t) = 3\big\}
  $$
  is **nonempty**. Moreover, there **exists** a minimizing witness $(X_0, P_0, u_0, v_0)$ achieving $D_*$ in which $v_0 \in I_{\mathrm{iso}}(X_0)$ is an **isolated** minimum vertex of $X_0$.

### 1.3. Preliminary lemma: automatic bridge avoidance of isolated contacts

We record a two-line consequence of `(A2b)` and `(A3)` that governs both Theorem 1 and Theorem 2.

**Lemma 1.1 (Automatic Internal Avoidance of $U_{\mathrm{br}}(X)$).** *Let $X \in \operatorname{supp}(\tilde{f})$, $P \in \mathcal{B}_3(X)$, $p \in V(P)$, and $v \in I_{\mathrm{iso}}(X)$. Let $\Gamma = (w_0, w_1, \dots, w_{D_* + 1})$ be **any** simple path of length $D_* + 1$ in $X$ from $w_0 = p$ to $w_{D_* + 1} = v$. Then:*
1. *$V(\Gamma) \cap U_{\mathrm{br}}(X) = \{p\}$ (all internal vertices $w_1, \dots, w_{D_*}$ and $v$ lie outside $U_{\mathrm{br}}(X)$);*
2. *$w_1 \in N_X(p) \setminus V(P) \subseteq A(P)$, the suffix $(w_1, \dots, w_{D_* + 1})$ lies wholly inside $K_P$, and $\operatorname{dist}_{K_P}(w_1, v) = D_*$ (so $(X, P, w_1, v)$ is a minimizing witness achieving $D_*$ with first edge $v w_{D_*}$).*

*Proof.* Since $v \in I_{\mathrm{iso}}(X)$, $v \notin U_{\mathrm{br}}(X)$. Suppose some internal vertex $w_j$ ($1 \le j \le D_*$) lies in $U_{\mathrm{br}}(X)$. If $w_j \in V(P)$, then the suffix $(w_j, \dots, w_{D_* + 1})$ joins $w_j \in V(P)$ to $v \in T_P$ with length $(D_* + 1) - j \le D_*$, contradicting `(A2b)`. If $w_j \in V(Q)$ for some $Q \in \mathcal{B}_3(X) \setminus \{P\}$, then the prefix $(w_0, \dots, w_j)$ joins $p \in V(P)$ to $w_j \in V(Q)$ with length $j \le D_*$, contradicting `(A3)`. Thus $V(\Gamma) \cap U_{\mathrm{br}}(X) = \{p\}$. Consequently $w_1 \in N_X(p) \setminus V(P) \subseteq A(P)$, the suffix $(w_1, \dots, w_{D_* + 1})$ lies in $K_P$ with length $D_*$, and `(A2)` forces $\operatorname{dist}_{K_P}(w_1, v) = D_*$. $\square$

---

## 2. Main Theorems

### Theorem 1 (Arbitrary-$\mu_3$ Disjoint $(3, 4)$-Path Exchange, `(MASTER)` Exterior Exclusion, Seven-Site $BKG(7, 3)$ Mobility, and General Directional Uniqueness)

Let $(G, H)$ be a hypothetical connected $\{\delta, \delta + 1\}$-bidegreed ERC rival pair ($\delta \ge 2$, $q \ge \delta + 1$, $\rho = 3$, **arbitrary $\mu_3 \ge 1$**). Let $X \in \operatorname{supp}(\tilde{f})$, $P \in \mathcal{B}_3(X)$, $a \in V(P)$, $c_0 \in I_{\mathrm{iso}}(X)$, and let $\Gamma = (a, u, \dots, z_2, c_1, c_0)$ be **any** simple path of length $D_* + 1$ in $X$ from $a$ to $c_0$ (with $R_0 := (c_0, c_1, z_2, \dots, u) \subseteq K_P$ of length $D_*$ by Lemma 1.1). Write $\mathcal{Q}_{\mathrm{ext}} := \mathcal{B}_3(X) \setminus \{P\}$ ($|\mathcal{Q}_{\mathrm{ext}}| = \mu_3 - 1$) and $U_{\mathrm{ext}} := \bigsqcup_{Q \in \mathcal{Q}_{\mathrm{ext}}} V(Q)$. Then:

1. **(Unique isolated replacement $4$-path)** The replacement set $R_{c_1}(X, P, c_0) := \{t \in T_P \setminus \{c_0\} : \operatorname{dist}_{K_P - c_0 c_1}(c_1, t) = 3\}$ is a singleton $\{c_4\}$ with $c_4 \in I_{\mathrm{iso}}(X) \setminus \{c_0\}$, and there is a unique shortest length-$3$ path $Q_0 = (c_1, c_2, c_3, c_4)$ in $K_P - c_0 c_1$ from $c_1$ to $c_4$; moreover, $L_4 := (c_0, c_1, c_2, c_3, c_4)$ is an induced $4$-path in $K_P$ completely vertex-disjoint from $V(P) \cup U_{\mathrm{ext}}$ with zero edges to $V(P)$ in $X$. Setting $V_0 := V(P) \sqcup V(L_4)$ ($|V_0| = 9$) and $H_{\mathrm{ext}} := X - E(P) - E(L_4)$:
   - $V_0$ is an independent set in $H_{\mathrm{ext}}$ disjoint from $U_{\mathrm{ext}}$, and every $w \in V_0$ has degree $k = \delta - 1$ in $H_{\mathrm{ext}}$;
   - for every partition $V_0 = S \sqcup V_C$ ($|S| = 4, |V_C| = 5$), unoriented $4$-path $P'$ on $S$, and unoriented $5$-path $L'$ on $V_C$, writing $Y(P'; L') := H_{\mathrm{ext}} + P' + L'$, whenever $Y(P'; L') \in \operatorname{supp}(\tilde{f})$ we have $\mathcal{B}_3(Y(P'; L')) = \{P'\} \sqcup \mathcal{Q}_{\mathrm{ext}}$ and $I_{\mathrm{iso}}(Y(P'; L')) = (I_{\mathrm{iso}}(X) \setminus \{c_0, c_4\}) \sqcup \partial L'$.
2. **(Zero-circularity contact avoidance and exterior-completion exclusion in `(MASTER)`)** The subpath $R := (a, u, \dots, z_2, c_1) = \Gamma - c_0$ has length $D_*$ in $H_{\mathrm{ext}}$ with all internal vertices $u, \dots, z_2$ in $V \setminus (V_0 \cup U_{\mathrm{ext}})$ (in particular $z_2 \ne c_2$ and $V(R) \cap V_0 = \{a, c_1\}$). Furthermore, in **every** $(m - 1)$-edge two-path card $Z = H_{\mathrm{ext}} + P' + Q'$ ($V(P') \sqcup V(Q') = V_0 \setminus \{c\}$, $c \in V_0$), **every** exterior completion $Z + c s$ ($s \in V_\delta(Z) \setminus (\partial P' \cup \partial Q')$) satisfies $\tilde{f}(Z + c s) = 0$. Consequently, the normalized fiber $F(P'; L') := \tilde{f}(Y(P'; L')) = \operatorname{sgn}_S(P') \Psi(S; L')$ satisfies the exact $315$-parameter Master Formula `(MASTER)` of `TWO_PATH_EXCHANGE_ERC.md` Theorem 4.2 verbatim.
3. **(Seven-site $BKG(7, 3)$ mobility)** Put $U := V_0 \setminus \{a, c_1\}$ ($|U| = 7$). Then $F$ is uniquely determined up to a single global sign $\pm 1$ on all $126 \times 12 \times 60$ graphs $Y(P'; L')$: specifically, $|\operatorname{supp}(F)| = 20{,}160$, with $F(P'; L') \in \{-1, +1\}$ (nonzero) **if and only if**:
   - **(Type `01`):** $V(P') = \{a\} \cup A$ for some $A \in \binom{U}{3}$, and $c_1$ lies at internal position $1$ or $3$ of $L'$ (the remaining four vertices of $U \setminus A$ occupying the other four positions of $L'$ in **arbitrary** order); or
   - **(Type `10`):** $V(P') = \{c_1\} \cup B$ for some $B \in \binom{U}{3}$, and $a$ lies at internal position $1$ or $3$ of $L'$ (the remaining four vertices of $U \setminus B$ occupying the other four positions of $L'$ in **arbitrary** order).
4. **(General Directional Uniqueness — arbitrary $\mu_3 \ge 1$)** For any $X \in \operatorname{supp}(\tilde{f})$, any $P \in \mathcal{B}_3(X)$, any $c_0 \in I_{\mathrm{iso}}(X)$, and any neighbor $c_1 \in N_X(c_0)$, there is **at most one** vertex $a \in V(P)$ for which $X$ contains a simple path of length $D_* + 1$ from $a$ to $c_0$ whose last edge is $c_1 c_0$.

---

### Theorem 2 (Arbitrary-$\mu_3$ Endpoint-Balance Lemma)

Under the hypotheses of Theorem 1, for every $X \in \operatorname{supp}(\tilde{f})$ and every $p \in U_{\mathrm{br}}(X)$, define the **isolated minimizing contact count**
$$
m_X(p) := \Big|\big\{\text{simple paths in } X \text{ of length } D_* + 1 \text{ from } p \text{ to a vertex of } I_{\mathrm{iso}}(X)\big\}\Big|. \tag{2}
$$
Then for every $X \in \operatorname{supp}(\tilde{f})$ and every shortest $3$-bridge $P = (x_0, x_1, x_2, x_3) \in \mathcal{B}_3(X)$,
$$
m_X(x_0) = m_X(x_1) = m_X(x_2) = m_X(x_3). \tag{EB}
$$
In particular, if one vertex of $P$ admits an isolated minimizing contact of length $D_* + 1$, then **all four** vertices of $P$ do.

---

### Theorem 3 (Exchange-System Growth Closure — Unconditional Vanishing at $\rho = 3$)

No connected $\{\delta, \delta + 1\}$-bidegreed ERC rival pair $(G, H)$ ($\delta \ge 2$, $q \ge \delta + 1$, $\rho = 3$, arbitrary $\mu_3 \ge 1$) exists.

---

### Theorem 4 (Complete Unconditional Closure of Regime 1 of the Edge Reconstruction Conjecture)

Every connected finite simple graph $G$ with $m = |E(G)| \ge 4$ edges whose vertex degrees all lie in $\{\delta, \delta + 1\}$ for some integer $\delta \ge 1$ (covering all regular graphs, all paths, and all connected $\{\delta, \delta + 1\}$-bidegreed graphs for every $\delta \ge 1$, every $q$, every $\rho$, and every $\mu$) is **unconditionally edge-reconstructible**.

---

## 3. Complete Computer-Free Proofs

### Step 1. Proof of Theorem 1 (Arbitrary-$\mu_3$ Exchange, Exterior Exclusion, Mobility, and Directional Uniqueness)

Fix $X \in \operatorname{supp}(\tilde{f})$ (replacing $\tilde{f}$ by $-\tilde{f}$ if necessary so that $\tilde{f}(X) = +1$), $P \in \mathcal{B}_3(X)$, $a \in V(P)$, $c_0 \in I_{\mathrm{iso}}(X)$, and a simple path $\Gamma = (a, u, \dots, z_2, c_1, c_0)$ of length $D_* + 1$ in $X$. Write $\mathcal{Q}_{\mathrm{ext}} := \mathcal{B}_3(X) \setminus \{P\}$ and $U_{\mathrm{ext}} := \bigsqcup_{Q \in \mathcal{Q}_{\mathrm{ext}}} V(Q)$.

**Reduction to $a = x_0$ (endpoint of $P$) without altering $X - E(P)$:**
If $a$ is an internal vertex of $P$, apply fixed-vertex `(SPS-4)` to permute $V(P)$ via a transposition $\tau \in S_4$ moving $a$ to an endpoint of $P_\tau$, forming $X_\tau := (X - E(P)) + P_\tau \in \operatorname{supp}(\tilde{f})$. Because $V(P) \cap U_{\mathrm{ext}} = \varnothing$ by `(A1)`, all $\mu_3 - 1$ bridges of $\mathcal{Q}_{\mathrm{ext}}$ retain all their edges and vertex degrees in $X_\tau$ and remain shortest $3$-bridges of $X_\tau$; since $P_\tau$ is also a shortest $3$-bridge of $X_\tau$ and $\mu_3(X_\tau) = \mu_3$, we have $\mathcal{B}_3(X_\tau) = \{P_\tau\} \sqcup \mathcal{Q}_{\mathrm{ext}}$, hence $U_{\mathrm{br}}(X_\tau) = U_{\mathrm{br}}(X)$ and $I_{\mathrm{iso}}(X_\tau) = I_{\mathrm{iso}}(X)$. By Lemma 1.1, $\Gamma$ uses no edge of $E(P)$, so $\Gamma \subseteq X - E(P) = X_\tau - E(P_\tau)$ survives verbatim in $X_\tau$. Moreover, $H_{\mathrm{ext}} = X - E(P) - E(L_4) = X_\tau - E(P_\tau) - E(L_4)$ and $V_0 = V(P) \sqcup V(L_4)$ are identical for $(X, P)$ and $(X_\tau, P_\tau)$, and $X$ itself is recovered as a Type-`01` state $Y(P; L_4)$ on $V_0$ with $\tilde{f}(X) = -\tilde{f}(X_\tau) \ne 0$. Thus, relabeling $(X_\tau, P_\tau)$ as $(X, P)$ (and re-normalizing sign so $\tilde{f}(X) = +1$), we assume without loss of generality that $P = (x_0, x_1, x_2, x_3)$ with **$a = x_0$** and $u \in B_0(P)$.

#### 1.1. Proof of Part 1 (Unique isolated replacement $4$-path $L_4$)

By Lemma 1.1, $R_0 := (c_0, c_1, z_2, \dots, u) \subseteq K_P$ avoids $U_{\mathrm{ext}}$ and achieves $\operatorname{dist}_{K_P}(c_0, u) = D_*$ with first edge $c_0 c_1$. Form the $(m - 1)$-edge deficient card $Z_0 := X - c_0 c_1$.

1. **Exact $3$-term contraction at $Z_0$:** By `GLOBAL_CONTRACTION_AND_GENERAL_WALLS_ERC.md` Theorem 1.4 (which holds unconditionally for arbitrary $\mu_3 \ge 1$), no $s \in T_P \setminus \{c_0\}$ gives $Z_0 + c_0 s \in \operatorname{supp}(\tilde{f})$, and **exactly one** of $Z_0 + c_0 x_0$ and $Z_0 + c_0 x_3$ belongs to $\operatorname{supp}(\tilde{f})$, with coefficient $-\tilde{f}(X) = -1$. Let $i_0 \in \{0, 3\}$ be this unique index and set $X' := Z_0 + c_0 x_{i_0} \in \operatorname{supp}(\tilde{f})$ ($\tilde{f}(X') = -1$).
2. **Survival of $\mathcal{Q}_{\mathrm{ext}}$ and uniqueness of the replacement bridge $Q_0$:** Because $V(R_0) \cap U_{\mathrm{ext}} = \varnothing$ (Lemma 1.1) and $V(P) \cap U_{\mathrm{ext}} = \varnothing$ (`(A1)`), none of $c_0, c_1, x_{i_0}$ lies in $U_{\mathrm{ext}}$. Hence every bridge $Q \in \mathcal{Q}_{\mathrm{ext}}$ retains all its edges and exact vertex degrees in $X'$ and therefore belongs to $\mathcal{B}_3(X')$. Meanwhile $P$ is destroyed in $X'$ (since $d_{X'}(x_{i_0}) = \delta + 1$). Because $|\mathcal{B}_3(X')| = \mu_3 = 1 + |\mathcal{Q}_{\mathrm{ext}}|$, $X'$ contains **precisely one** shortest $3$-bridge outside $\mathcal{Q}_{\mathrm{ext}}$.
3. **Identification of $Q_0$ and $L_4$ via `(A4)`:** By `(A4)`, $R_{c_1}(X, P, c_0) = \{t \in T_P \setminus \{c_0\} : \operatorname{dist}_{K_P - c_0 c_1}(c_1, t) = 3\} \ne \varnothing$. For **any** $t \in R_{c_1}$ and **any** shortest length-$3$ path $Q = (c_1, c_2, c_3, t) \subseteq K_P - c_0 c_1$, both $c_1$ and $t$ belong to $M(X')$, and since $\rho(X') = 3$, the internal vertices $c_2, c_3$ necessarily lie in $L(X')$; thus $Q$ is a shortest $3$-bridge of $X'$, distinct from every bridge in $\mathcal{Q}_{\mathrm{ext}}$ (since $c_1 \notin U_{\mathrm{ext}}$). Uniqueness of the replacement bridge in $\mathcal{B}_3(X') \setminus \mathcal{Q}_{\mathrm{ext}}$ immediately forces:
   - $R_{c_1} = \{c_4\}$ is a singleton for a unique $c_4 \in T_P \setminus \{c_0\}$;
   - $Q_0 = (c_1, c_2, c_3, c_4)$ is the **unique** shortest $c_1$–$c_4$ path in $K_P - c_0 c_1$, and $\mathcal{B}_3(X') = \{Q_0\} \sqcup \mathcal{Q}_{\mathrm{ext}}$;
   - by `(A1)` applied to $X'$, $V(Q_0) \cap U_{\mathrm{ext}} = \varnothing$; hence $c_4 \in T_P \setminus U_{\mathrm{ext}} = I_{\mathrm{iso}}(X)$ is an **isolated** minimum vertex of $X$, and $L_4 := (c_0, c_1, c_2, c_3, c_4)$ is disjoint from $V(P) \cup U_{\mathrm{ext}}$.
4. **Independence of $V_0$ in $H_{\mathrm{ext}}$ and bridge-set stability:**
   - $c_0, c_4 \in T_P$ have no edges to $V(P)$ in $X$. For each $j \in \{1, 2, 3\}$, $\min(\operatorname{dist}_{K_P}(c_j, c_0), \operatorname{dist}_{K_P}(c_j, c_4)) \le 2 < 3$, so `(A1)` ($C_{\mathrm{dist}}(K_P) = \varnothing$) forces $c_j \notin W_P$; in particular $c_j \notin A(P)$, so $c_j$ has no edge to $V(P)$ in $X$.
   - Since $\operatorname{girth}(X) \ge 5$ and $M(X)$ is independent ($x_0 x_3, c_0 c_4 \notin E(X)$), neither $P$ nor $L_4$ has any chord in $X$.
   - Hence $V_0 := V(P) \sqcup V(L_4)$ ($|V_0| = 9$) is independent in $H_{\mathrm{ext}} := X - E(P) - E(L_4)$, disjoint from $U_{\mathrm{ext}}$, and every $w \in V_0$ has degree $k = \delta - 1$ in $H_{\mathrm{ext}}$ (endpoints lose $1$ edge from degree $\delta$, internal vertices lose $2$ edges from degree $\delta + 1$).
   - Consequently, for every partition $V_0 = S \sqcup V_C$ ($|S| = 4, |V_C| = 5$), unoriented $4$-path $P'$ on $S$, and unoriented $5$-path $L'$ on $V_C$, the graph $Y(P'; L') := H_{\mathrm{ext}} + P' + L'$ is simple and $\{\delta, \delta + 1\}$-bidegreed. Whenever $Y(P'; L') \in \operatorname{supp}(\tilde{f})$, every $Q \in \mathcal{Q}_{\mathrm{ext}}$ is untouched (since $V_0 \cap U_{\mathrm{ext}} = \varnothing$) and remains a shortest $3$-bridge, while $P'$ is a $\mu_3$-th shortest $3$-bridge on $S \subset V_0$; since $\mu_3(Y(P'; L')) = \mu_3$, necessarily $\mathcal{B}_3(Y(P'; L')) = \{P'\} \sqcup \mathcal{Q}_{\mathrm{ext}}$ and $I_{\mathrm{iso}}(Y(P'; L')) = (I_{\mathrm{iso}}(X) \setminus \{c_0, c_4\}) \sqcup \partial L'$. This proves Part 1.

#### 1.2. Proof of Part 2 (Zero-circularity contact avoidance and `(MASTER)` exterior-completion exclusion)

We establish $z_2 \ne c_2$, $V(R) \cap V_0 = \{x_0, c_1\}$, and $i_0 = 0$ **before** invoking `(MASTER)`, eliminating exterior completions of $Z''$ directly via `(A3)`.

1. **Zero-circularity proof that $z_2 \ne c_2$:**
   In $X' = X - c_0 c_1 + c_0 x_{i_0} \in \operatorname{supp}(\tilde{f})$ ($\tilde{f}(X') = -1$), $Q_0 = (c_1, c_2, c_3, c_4) \in \mathcal{B}_3(X')$. Applying fixed-vertex `(ROT)` once to $Q_0$ (`TWO_PATH_EXCHANGE_ERC.md` Step 1.1, which holds for arbitrary $\mu_3 \ge 1$) gives
   $$
   X'' := X' - c_1 c_2 + c_4 c_1 = H_{\mathrm{ext}} + (P \cup \{c_0 x_{i_0}\}) + Q_0^{(1)} \in \operatorname{supp}(\tilde{f}), \qquad Q_0^{(1)} := (c_2, c_3, c_4, c_1),
   $$
   with $\tilde{f}(X'') = -\tilde{f}(X') = +1$. Delete $c_0 x_{i_0}$ from $X''$ to form the $(m - 1)$-edge card
   $$
   Z'' := X'' - c_0 x_{i_0} = H_{\mathrm{ext}} + P + Q_0^{(1)}.
   $$
   In $Z''$, $c_0$ is the unique degree-$(\delta - 1)$ vertex, $V_\delta(Z'') = \{x_0, x_3, c_1, c_2\} \sqcup (M(X) \setminus \{x_0, x_3, c_0, c_4\})$, and $Z''$ contains $\mu_3 + 1$ pairwise vertex-disjoint length-$3$ $(\delta, \delta + 1)$-bridges: $P$, $Q_0^{(1)}$, and all $\mu_3 - 1$ bridges of $\mathcal{Q}_{\mathrm{ext}}$. Inspect every candidate completion $Z'' + c_0 s \in \operatorname{supp}(\tilde{f})$ ($s \in V_\delta(Z'')$):
   - **Exterior destinations $s \in V_\delta(Z'') \setminus \{x_0, x_3, c_1, c_2\}$:**
     - If $s \notin U_{\mathrm{ext}}$, then all $\mu_3 + 1$ bridges $\{P, Q_0^{(1)}\} \sqcup \mathcal{Q}_{\mathrm{ext}}$ survive in $Z'' + c_0 s$, contradicting $\mu_3(Z'' + c_0 s) = \mu_3$.
     - If $s \in \partial Q_{\mathrm{ext}}$ for some $Q_{\mathrm{ext}} \in \mathcal{Q}_{\mathrm{ext}}$, then $Z'' + c_0 s$ destroys $Q_{\mathrm{ext}}$ while leaving **both $P$ and $Q_0^{(1)}$ intact as distinct shortest $3$-bridges** of $Z'' + c_0 s$. Notice that $E(X) \setminus E(Z'') = \{c_0 c_1, c_1 c_2\}$. Follow the simple length-$D_*$ path $\Gamma - c_0 = (x_0, u, \dots, z_2, c_1) \subseteq X - c_0$ from $x_0 \in V(P)$ until its **first** vertex $q \in V(Q_0^{(1)}) = \{c_1, c_2, c_3, c_4\}$ (which exists since $c_1 \in V(Q_0^{(1)})$). Because $c_0$ does not lie on $\Gamma - c_0$ and no edge before $q$ has both endpoints in $V(Q_0^{(1)})$, the prefix $(x_0, u, \dots, q)$ uses neither $c_0 c_1$ nor $c_1 c_2$, so it lies entirely inside $Z'' \subset Z'' + c_0 s$ with length $\le D_*$. Hence $\operatorname{dist}_{Z'' + c_0 s}(V(P), V(Q_0^{(1)})) \le D_* < D_* + 1$, contradicting `(A3)`!
   - **Opposite endpoint $s = x_{3 - i_0}$:** If $Y^* := Z'' + c_0 x_{3 - i_0} \in \operatorname{supp}(\tilde{f})$, then $Q_0^{(1)} \in \mathcal{B}_3(Y^*)$, and applying fixed-vertex `(ROT)` backward on $Q_0^{(1)}$ (deleting $c_4 c_1$, restoring $c_1 c_2$) forces $\tilde{f}(Z_0 + c_0 x_{3 - i_0}) = -\tilde{f}(Y^*) \ne 0$, contradicting Step 1.1.1 (where $X$ and $X' = Z_0 + c_0 x_{i_0}$ already saturated `(ED)` at $Z_0$).

   Therefore `(ED)` at $Z''$ leaves only $X''$, $Y_1 := Z'' + c_0 c_2$, and $Y_2 := Z'' + c_0 c_1$, giving $\tilde{f}(Y_1) + \tilde{f}(Y_2) = -\tilde{f}(X'') = -1$, so at least one of $Y_1, Y_2$ belongs to $\operatorname{supp}(\tilde{f})$.
   Now suppose for contradiction that **$z_2 = c_2$**. Since $R_0 = (c_0, c_1, c_2, z_3, \dots, u)$ is simple, the suffix $R_2 := (c_2, z_3, \dots, u)$ has length $D_* - 2$ and avoids $\{c_0, c_1\}$, hence avoids $\{c_0 c_1, c_1 c_2\}$ and survives in both $K_P(Y_1)$ and $K_P(Y_2)$ (note $u \in B_0(P)$ lies outside $V(L_4)$ since $V(L_4)$ sends no edges to $V(P)$, so $u \in A(P; Y_j) \setminus \{c_0, c_2\}$):
   - if $Y_1 \in \operatorname{supp}(\tilde{f})$, then $c_0 \in T_P(Y_1)$ and $c_0 c_2 \in E(K_P(Y_1))$ give $\operatorname{dist}_{K_P(Y_1)}(c_0, u) \le 1 + (D_* - 2) = D_* - 1 < D_*$, contradicting `(1)`;
   - if $Y_2 \in \operatorname{supp}(\tilde{f})$, then $c_2 \in T_P(Y_2)$ gives $\operatorname{dist}_{K_P(Y_2)}(c_2, u) \le D_* - 2 < D_*$, contradicting `(1)`.
   Thus **$z_2 \ne c_2$**.

2. **Proof that $R := \Gamma - c_0 = (x_0, u, \dots, z_2, c_1)$ avoids $V_0 \setminus \{x_0, c_1\}$ and $i_0 = 0$:**
   In $(X', Q_0) \in \mathscr{M}$ ($K' := X' - V(Q_0)$), since $L_4$ is chordless in $X$, $z_2 \notin \{c_0, c_2\}$, and $R_0 \subseteq K_P$ avoids $V(P)$, we have $z_2 \notin V_0$ and $c_1 z_2 \in E(X')$, so $z_2 \in A(Q_0; X')$ (attached to $c_1$). Put $R_1 := (c_1, z_2, \dots, u) \subseteq K_P - c_0 c_1$. If $R_1$ met $V(Q_0) \setminus \{c_1\} = \{c_2, c_3, c_4\}$ (impossible when $D_* = 3$, since $R_1 = (c_1, z_2, u)$ and $z_2, u \notin V_0$), let $z_a \in \{c_2, c_3, c_4\}$ ($3 \le a \le D_* - 1$) be the first such vertex along $R_1$. Then $z_{a - 1} \notin V(Q_0)$ is adjacent to $z_a \in V(Q_0) \setminus \{c_1\}$, so $z_{a - 1} \in A(Q_0; X')$: if $a = 3$, then $z_2 = z_{a - 1}$ is adjacent to both $c_1$ and $z_3 \in V(Q_0) \setminus \{c_1\}$, contradicting pairwise disjointness of the attachment blocks of $Q_0$ in $X'$; if $a \ge 4$, then $(z_2, \dots, z_{a - 1}) \subseteq K'$ joins distinct vertices $z_2, z_{a - 1} \in A(Q_0; X')$ at distance $\le a - 3 \le D_* - 4 < D_*$, contradicting `(1)`. Because $c_0 \notin V(R_1)$ (as $R_0$ is simple) and $V(R_1) \cap V(P) = \varnothing$, we obtain $V(R_1) \cap V_0 = \{c_1\}$; combined with Lemma 1.1 ($V(\Gamma) \cap U_{\mathrm{ext}} = \varnothing$), **$R = (x_0, u, \dots, z_2, c_1) \subseteq H_{\mathrm{ext}}$ has length $D_*$ with all internal vertices in $V \setminus (V_0 \cup U_{\mathrm{ext}})$**.

   Moreover, **$i_0 = 0$**: if $i_0 = 3$, then in $(X', Q_0) \in \mathscr{M}$, $x_0 \in T_{Q_0}(X')$, $z_2 \in A(Q_0; X')$, and the path $(z_2, \dots, u, x_0) \subseteq K'$ has length $(D_* - 2) + 1 = D_* - 1 < D_*$, contradicting `(1)`.

3. **Unconditional exterior-completion exclusion in ALL $315$ nine-vertex `(MASTER)` cards:**
   Let $c \in V_0$, let $V_0 \setminus \{c\} = S_A \sqcup S_B$ ($|S_A| = |S_B| = 4$), let $P'$ be an unoriented $4$-path on $S_A$ and $Q'$ an unoriented $4$-path on $S_B$, and form the $(m - 1)$-edge card $Z := H_{\mathrm{ext}} + P' + Q'$. In $Z$, $c$ is the unique degree-$(\delta - 1)$ vertex, $V_\delta(Z) = \partial P' \sqcup \partial Q' \sqcup \partial U_{\mathrm{ext}} \sqcup (I_{\mathrm{iso}}(X) \setminus \{c_0, c_4\})$, and $Z$ contains $\mu_3 + 1$ pairwise vertex-disjoint length-$3$ $(\delta, \delta + 1)$-bridges: $P'$, $Q'$, and $\mathcal{Q}_{\mathrm{ext}}$.
   Suppose for contradiction that $Y := Z + c s \in \operatorname{supp}(\tilde{f})$ for some **exterior** destination $s \in V_\delta(Z) \setminus (\partial P' \cup \partial Q')$.
   - If $s \in I_{\mathrm{iso}}(X) \setminus \{c_0, c_4\}$, then all $\mu_3 + 1$ bridges $\{P', Q'\} \sqcup \mathcal{Q}_{\mathrm{ext}}$ survive in $Y$, contradicting $\mu_3(Y) = \mu_3$.
   - If $s \in \partial Q_{\mathrm{ext}}$ for some $Q_{\mathrm{ext}} \in \mathcal{Q}_{\mathrm{ext}}$, then $d_Y(c) = \delta$ (so $c \in M(Y) \setminus (S_A \cup S_B) = T_{P'}(Y) \cap T_{Q'}(Y)$), while **both $P'$ and $Q'$ survive as distinct shortest $3$-bridges of $Y$**. Now inspect the fixed length-$D_*$ path $R = (x_0, u, \dots, z_2, c_1) \subseteq H_{\mathrm{ext}} \subseteq Z \subset Y$, whose internal vertices lie in $V \setminus V_0$ (hence outside $S_A \cup S_B$), across the three exhaustive placements of the distinct pair $\{x_0, c_1\} \subset V_0 = S_A \sqcup S_B \sqcup \{c\}$:
     1. *One of $x_0, c_1$ lies in $S_A$ and the other in $S_B$* ($140$ card types): $R$ joins $V(P')$ to $V(Q')$ in $Y$ at length $D_* < D_* + 1$, contradicting `(A3)`.
     2. *Both $x_0, c_1$ lie in $S_A$, or both in $S_B$* ($105$ card types): $R$ joins two distinct vertices of $V(P')$ (resp. $V(Q')$) in $Y$ with all internal vertices outside $V(P')$ (resp. $V(Q')$) at length $D_* < D_* + 2$, contradicting `(A2a)`.
     3. *One of $x_0, c_1$ equals $c$ and the other lies in $S_A \cup S_B$* ($70$ card types): $R$ joins $c \in T_{P'}(Y)$ (resp. $T_{Q'}(Y)$) to a vertex of $V(P')$ (resp. $V(Q')$) in $Y$ at length $D_* < D_* + 1$, contradicting `(A2b)`.

   Hence $\tilde{f}(Z + c s) = 0$ for every exterior destination $s$ in all $140 + 105 + 70 = 315$ card types! Since `(SPS-4)` holds for arbitrary $\mu_3 \ge 1$, the factoring $F(P'; L') = \operatorname{sgn}_S(P') \Psi(S; L')$, the $4$-term separation equation `(6)` of `TWO_PATH_EXCHANGE_ERC.md`, and odd-cycle inversion over $\mathbb{Z}_5$ follow verbatim, establishing `(MASTER)` for arbitrary $\mu_3 \ge 1$. This proves Part 2.

#### 1.3. Proof of Part 3 (Seven-site $BKG(7, 3)$ mobility)

Put $U := V_0 \setminus \{x_0, c_1\}$ ($|U| = 7$). Because $R = (x_0, u, \dots, z_2, c_1) \subseteq H_{\mathrm{ext}}$ has length $D_*$ with all internal vertices outside $V_0$, for every supported graph $Y = Y(P'; L') \in \operatorname{supp}(\tilde{f})$ ($V(P') = S$, $V(L') = V_C = V_0 \setminus S$):
- **Type `11` ($\{x_0, c_1\} \subseteq S$):** $R$ joins two distinct vertices of $V(P')$ with all internal vertices outside $V(P')$ at length $D_* < D_* + 2$, contradicting `(A2a)`. Thus $\Psi(S; \cdot) \equiv 0$.
- **Type `01` ($S = \{x_0\} \cup A$, $A \in \binom{U}{3}$):** If $c_1 \in \partial L'$, then $c_1 \in M(Y) \setminus S = T_{P'}(Y)$ and $R$ gives $\operatorname{dist}_Y(x_0, c_1) \le D_* < D_* + 1$, contradicting `(A2b)`. Thus $\Psi(\{x_0\} \cup A; L') = 0$ whenever $c_1 \in \partial L'$.
- **Type `10` ($S = \{c_1\} \cup B$, $B \in \binom{U}{3}$):** Symmetrically, if $x_0 \in \partial L'$, then $x_0 \in T_{P'}(Y)$ and $R$ gives $\operatorname{dist}_Y(c_1, x_0) \le D_* < D_* + 1$, contradicting `(A2b)`. Thus $\Psi(\{c_1\} \cup B; L') = 0$ whenever $x_0 \in \partial L'$.

The purely algebraic deduction from `(MASTER)` in `TWO_PATH_EXCHANGE_ERC.md` Step 4.3.3 now applies without changing a single symbol: on each Type-`01` set $\{x_0\} \cup A$, the six equations $c_1 \in \partial L'$ force $m_{c_1} = 0$ and all four $m_v$ ($v \in U \setminus A$) equal to a single scalar $\alpha(A)$; symmetrically on each Type-`10` set $\{c_1\} \cup B$, $n_{x_0} = 0$ and all four $n_v$ ($v \in U \setminus B$) equal a single scalar $\beta(B)$; consequently every Type-`00` set ($S \subset U$) has all five weights zero ($\Psi(S; \cdot) \equiv 0$); and antisymmetry $\lambda(\{x_0\} \cup A, \{c_1\} \cup B; c) = -\lambda(\{c_1\} \cup B, \{x_0\} \cup A; c)$ propagates $\alpha(A) = \pm \beta(B)$ across the connected $4$-regular bipartite Kneser graph $BKG(7, 3)$ ($35 + 35 = 70$ vertices). Since $\alpha(V(P) \setminus \{x_0\}) = \pm \Psi(V(P); L_4) = \pm 1 \ne 0$, every $\alpha(A)$ and $\beta(B)$ lies in $\{-1, +1\}$, proving Part 3.

#### 1.4. Proof of Part 4 (General Directional Uniqueness — arbitrary $\mu_3 \ge 1$)

Suppose for contradiction that some $X \in \operatorname{supp}(\tilde{f})$, $P \in \mathcal{B}_3(X)$, $c_0 \in I_{\mathrm{iso}}(X)$, and $c_1 \in N_X(c_0)$ admit **two distinct** vertices $a, a' \in V(P)$ with simple length-$(D_* + 1)$ paths $\Gamma = (a, u, \dots, z_2, c_1, c_0)$ and $\Gamma' = (a', w, \dots, z'_2, c_1, c_0)$ in $X$ both ending with $c_1 c_0$. Applying `(SPS-4)` as above without changing $X - E(P)$, assume $P = (x_0, x_1, x_2, x_3)$ with $a = x_0$ and $a' = x_r$ ($r \in \{1, 2, 3\}$). Apply Parts 1–3 to $(X, P, x_0, c_0, \Gamma)$ to obtain $Q_0 = (c_1, c_2, c_3, c_4)$, $L_4 = (c_0, c_1, c_2, c_3, c_4)$, $V_0 = V(P) \sqcup V(L_4)$, $H_{\mathrm{ext}} = X - E(P) - E(L_4)$, and the supported graphs $Y_1, Y_2$ at $Z''$ (Step 1.2.1).

By Lemma 1.1 applied to $\Gamma'$, $R'_0 := (c_0, c_1, z'_2, \dots, w) \subseteq K_P$ is a simple path of length $D_*$ with $w \in B_r(P) \subseteq A(P) \setminus V(L_4)$, and $R'_1 := (c_1, z'_2, \dots, w) \subseteq K_P - c_0 c_1$ avoids $c_0$ and $V(P)$.
- **$z'_2 \ne c_2$:** In Step 1.2.1, at least one of $Y_1 = Z'' + c_0 c_2$ and $Y_2 = Z'' + c_0 c_1$ belongs to $\operatorname{supp}(\tilde{f})$, and **both** keep the entire bridge $P$ intact with $w \in B_r(P) \subseteq A(P; Y_j)$. If $z'_2 = c_2$, then the suffix $(c_2, z'_3, \dots, w)$ of length $D_* - 2$ avoids $\{c_0, c_1\}$ and survives in $K_P(Y_j)$, giving $\operatorname{dist}_{K_P(Y_1)}(c_0, w) \le D_* - 1 < D_*$ (if $Y_1 \in \operatorname{supp}(\tilde{f})$) or $\operatorname{dist}_{K_P(Y_2)}(c_2, w) \le D_* - 2 < D_*$ (if $Y_2 \in \operatorname{supp}(\tilde{f})$), contradicting `(1)`.
- **$R' := (x_r, w, \dots, z'_2, c_1) \subseteq H_{\mathrm{ext}}$ with all internal vertices in $V \setminus V_0$:** Exactly as in Step 1.2.2, $z'_2 \notin \{c_0, c_2\}$ and chordlessness of $L_4$ give $z'_2 \in A(Q_0; X')$ (attached to $c_1$). If $R'_1$ met $V(Q_0) \setminus \{c_1\}$ at a first vertex $z'_a$ ($3 \le a \le D_* - 1$, impossible when $D_* = 3$ since $z'_2, w \notin V_0$), then $z'_{a - 1} \in A(Q_0; X')$ would violate disjointness of attachment blocks of $Q_0$ (if $a = 3$) or `(1)` via $\operatorname{dist}_{K'}(z'_2, z'_{a - 1}) \le D_* - 4 < D_*$ (if $a \ge 4$). Hence $V(R'_1) \cap V_0 = \{c_1\}$, so $R' \subseteq H_{\mathrm{ext}}$ has length $D_*$ with all internal vertices outside $V_0$.
- **Contradiction with Type-`10` mobility:** Consider the Type-`10` short set $S_B := \{c_1, c_2, c_3, c_4\} = \{c_1\} \cup \{c_2, c_3, c_4\}$ (so $V_C = \{x_0, x_1, x_2, x_3, c_0\}$). Since $x_r \ne x_0$, choose any $5$-path $L'$ on $V_C$ having $x_0$ at position $1$ and **$x_r$ at position $0$** (an endpoint of $L'$). By Part 3, $Y := Y(Q_0; L') \in \operatorname{supp}(\tilde{f})$, with $Q_0 \in \mathcal{B}_3(Y)$ and $x_r \in \partial L' \subset T_{Q_0}(Y)$. Yet $R' \subseteq H_{\mathrm{ext}} \subset Y$ joins $c_1 \in V(Q_0)$ to $x_r \in T_{Q_0}(Y)$ at length $D_* < D_* + 1$, contradicting `(A2b)`! This proves Part 4 and completes Theorem 1. $\square$

---

### Step 2. Proof of Theorem 2 (Arbitrary-$\mu_3$ Endpoint-Balance Lemma)

Because $D_*$ is a global constant depending only on $(G, H)$, for any $X \in \operatorname{supp}(\tilde{f})$ the sets $\mathcal{B}_3(X)$, $U_{\mathrm{br}}(X)$, $\partial U_{\mathrm{br}}(X)$, and $I_{\mathrm{iso}}(X)$ are isomorphism-covariant, and hence the sum
$$
\Psi(X) := \sum_{p \in \partial U_{\mathrm{br}}(X)} m_X(p)
$$
is a graph isomorphism invariant: $X_1 \cong X_2 \implies \Psi(X_1) = \Psi(X_2)$.

Fix any $X \in \operatorname{supp}(\tilde{f})$ and any $P = (x_0, x_1, x_2, x_3) \in \mathcal{B}_3(X)$. For any **even** permutation $\sigma \in A_4$, define
$$
Y_\sigma := \big(X - E(P)\big) + P_\sigma, \qquad P_\sigma := \big(x_{\sigma(0)}, x_{\sigma(1)}, x_{\sigma(2)}, x_{\sigma(3)}\big).
$$
1. By fixed-vertex `(SPS-4)`, $\tilde{f}(Y_\sigma) = \operatorname{sgn}(\sigma) \tilde{f}(X) = \tilde{f}(X) \ne 0$. Because $(G, H)$ is a **two-orbit** ERC rival pair ($\tilde{f}^{-1}(+1) = \mathcal{L}(G)$ and $\tilde{f}^{-1}(-1) = \mathcal{L}(H)$), equal nonzero values force $Y_\sigma \cong X$, and therefore
   $$
   \Psi(Y_\sigma) = \Psi(X). \tag{3}
   $$
2. As verified at the start of Step 1, every bridge $Q \in \mathcal{B}_3(X) \setminus \{P\}$ is vertex-disjoint from $V(P)$ (`(A1)`), hence survives untouched in $Y_\sigma$, and comparing bridge counts gives $\mathcal{B}_3(Y_\sigma) = \{P_\sigma\} \sqcup (\mathcal{B}_3(X) \setminus \{P\})$. Consequently:
   $$
   U_{\mathrm{br}}(Y_\sigma) = U_{\mathrm{br}}(X), \qquad I_{\mathrm{iso}}(Y_\sigma) = I_{\mathrm{iso}}(X), \qquad \partial U_{\mathrm{br}}(Y_\sigma) = \big(\partial U_{\mathrm{br}}(X) \setminus \{x_0, x_3\}\big) \sqcup \{x_{\sigma(0)}, x_{\sigma(3)}\}.
   $$
3. **Invariance of individual counts $m_{Y_\sigma}(p) = m_X(p)$ for every $p \in U_{\mathrm{br}}(X)$:** By Lemma 1.1 applied in $X$ (resp. $Y_\sigma$) to **any** vertex $p \in U_{\mathrm{br}}(X) = U_{\mathrm{br}}(Y_\sigma)$ (whether $p \in V(P)$ or $p \in V(Q)$ for $Q \ne P$), every simple path of length $D_* + 1$ from $p$ to a vertex of $I_{\mathrm{iso}}(X) = I_{\mathrm{iso}}(Y_\sigma)$ has **all** its internal vertices outside $U_{\mathrm{br}}(X) = U_{\mathrm{br}}(Y_\sigma)$, and therefore uses **zero** edges of $E(P) \cup E(P_\sigma)$. Because $E(X) \triangle E(Y_\sigma) \subseteq E(P) \cup E(P_\sigma)$, the set of paths counted by $m_{Y_\sigma}(p)$ coincides identically with the set of paths counted by $m_X(p)$ for every $p \in U_{\mathrm{br}}(X)$.
4. Substituting $m_{Y_\sigma}(p) = m_X(p)$ into `(3)` cancels the identical sum over $\partial U_{\mathrm{br}}(X) \setminus \{x_0, x_3\}$, yielding
   $$
   m_X(x_{\sigma(0)}) + m_X(x_{\sigma(3)}) = m_X(x_0) + m_X(x_3) \qquad (\forall\, \sigma \in A_4). \tag{4}
   $$
   For any unordered pair $\{i, j\} \subset \{0, 1, 2, 3\}$, the two bijections sending $(0, 3) \mapsto (i, j)$ and $(0, 3) \mapsto (j, i)$ (extended to $\{1, 2\}$) have opposite parities, so one lies in $A_4$. Thus all six pairwise sums $m_X(x_i) + m_X(x_j)$ ($0 \le i < j \le 3$) equal the same constant $C$. For any distinct $i, j \in \{0, 1, 2, 3\}$, picking $r \in \{0, 1, 2, 3\} \setminus \{i, j\}$ yields $m_X(x_i) + m_X(x_r) = C = m_X(x_j) + m_X(x_r)$, hence $m_X(x_i) = m_X(x_j)$. $\square$

---

### Step 3. Proof of Theorem 3 (Exchange-System Growth Closure)

Assume for contradiction that a connected $\{\delta, \delta + 1\}$-bidegreed ERC rival pair $(G, H)$ exists ($\delta \ge 2$, $q \ge \delta + 1$, $\rho = 3$, $\mu_3 \ge 1$, $D_* \ge 3$).

#### 3.1. Definition of an $h$-stage exchange system

For an integer $h \ge 1$, an **$h$-stage exchange system** is a tuple
$$
\mathcal{E}_h = \Big(U_h,\; (b_1, \dots, b_h),\; (s_1, \dots, s_h),\; (R_1, \dots, R_h),\; H_h,\; \mathcal{Q}_{\mathrm{ext}},\; \mathcal{S}_h\Big)
$$
satisfying:
1. **(Vertex partition and fixed exterior)** $U_h \subseteq V$ (the **mobile set**) has size $|U_h| = 4 + 4h$; $B_h := \{b_1, \dots, b_h\} \subseteq V \setminus U_h$ consists of $h$ distinct **mark vertices**; $V_{\mathrm{sys}}(h) := U_h \sqcup B_h$ has size $4 + 5h$; $H_h$ is a simple graph on $V$ in which $V_{\mathrm{sys}}(h)$ is an **independent set** and every $w \in V_{\mathrm{sys}}(h)$ has degree $k = \delta - 1$ in $H_h$.
2. **(Fixed exterior short bridges)** $\mathcal{Q}_{\mathrm{ext}}$ is a set of $\mu_3 - 1$ pairwise vertex-disjoint length-$3$ paths in $H_h$ whose union $U_{\mathrm{ext}} := \bigsqcup_{Q \in \mathcal{Q}_{\mathrm{ext}}} V(Q)$ is disjoint from $V_{\mathrm{sys}}(h)$, with $\partial Q \subset V_\delta(H_h)$ and internal vertices of $Q$ in $V_{\delta + 1}(H_h)$ for every $Q \in \mathcal{Q}_{\mathrm{ext}}$. Set
   $$
   T_h := \big(V_\delta(H_h) \setminus V_{\mathrm{sys}}(h)\big) \setminus \partial U_{\mathrm{ext}}
   $$
   (the fixed set of **unused isolated minimum vertices** outside $V_{\mathrm{sys}}(h)$).
3. **(Supported state family $\mathcal{S}_h$)** $\mathcal{S}_h$ is a nonempty subset of $\operatorname{supp}(\tilde{f})$ consisting of graphs of the form
   $$
   X = H_h + P + L_1 + \dots + L_h, \tag{5}
   $$
   where $V_{\mathrm{sys}}(h) = V(P) \sqcup V(L_1) \sqcup \dots \sqcup V(L_h)$, $P$ is an unoriented $4$-path on a $4$-subset of $U_h$, and each $L_j$ ($1 \le j \le h$) is an unoriented $5$-path on $\{b_j\} \sqcup W_j$ ($W_j \subset U_h, |W_j| = 4$) in which **$b_j$ occupies internal position $1$ or $3$** (so $d_X(b_j) = k + 2 = \delta + 1$, and $b_j$ is adjacent in $L_j$ to a unique endpoint $e_j(X) \in \partial L_j \subset U_h$).
   *(Automatic bridge/isolated-set identity: for every $X \in \mathcal{S}_h$, because $V_{\mathrm{sys}}(h)$ is disjoint from $U_{\mathrm{ext}}$, all $\mu_3 - 1$ paths in $\mathcal{Q}_{\mathrm{ext}}$ together with $P$ form $\mu_3$ shortest $3$-bridges of $X$; since $\mu_3(X) = \mu_3$, we automatically have $\mathcal{B}_3(X) = \{P\} \sqcup \mathcal{Q}_{\mathrm{ext}}$ and $I_{\mathrm{iso}}(X) = T_h \sqcup \bigsqcup_{j=1}^h \partial L_j$.)*
4. **(Designated exterior contacts)** For each $j \in \{1, \dots, h\}$, $s_j \in U_h$ is a designated source and $R_j \subseteq H_h$ is a simple path of length $D_*$ in $H_h$ from $s_j$ to $b_j$ whose internal vertices all lie in $V \setminus (V_{\mathrm{sys}}(h) \cup U_{\mathrm{ext}})$.
5. **(Pairwise Mobility `(M1)`)** For every pair of distinct vertices $u, v \in U_h$, there exists a supported state $X \in \mathcal{S}_h$ whose active short bridge $P$ contains **both** $u$ and $v$.
6. **(Mark-to-Unused-Minimum Separation `(M2)`)** For every $j \in \{1, \dots, h\}$ and every $t \in T_h$,
   $$
   \operatorname{dist}_{H_h}(b_j, t) \ge D_* + 1. \tag{M2}
   $$

#### 3.2. Exchange-System Metric Lemma

**Lemma 3.1 (Exchange-System Metric Lemma).** *In any $h$-stage exchange system $\mathcal{E}_h$:*
1. *(Mobile-mobile separation)* For all distinct $u, v \in U_h$,
   $$
   \operatorname{dist}_{H_h}(u, v) \ge D_* + 2. \tag{IV.4}
   $$
2. *(Mobile-mark separation & source uniqueness)* For all $u \in U_h$ and all $j \in \{1, \dots, h\}$,
   $$
   \operatorname{dist}_{H_h}(u, b_j) \ge D_*, \qquad\text{and}\qquad \operatorname{dist}_{H_h}(u, b_j) = D_* \implies u = s_j. \tag{IV.5}
   $$
3. *(System-to-unused-minimum separation)* For all $x \in V_{\mathrm{sys}}(h) = U_h \sqcup B_h$ and all $t \in T_h$,
   $$
   \operatorname{dist}_{H_h}(x, t) \ge D_* + 1. \tag{IV.6}
   $$

*Proof.*
1. **Proof of `(IV.4)`:** If $\operatorname{dist}_{H_h}(u, v) = +\infty$, the bound holds trivially. Otherwise pick $X \in \mathcal{S}_h$ with $u, v \in V(P)$ by `(M1)`, and let $\gamma$ be a shortest $u$–$v$ path in $H_h$. Let $p' \in V(P) \setminus \{u\}$ be the **first** vertex of $V(P) \setminus \{u\}$ along $\gamma$ starting from $u$ (which exists since $v \in V(P) \setminus \{u\}$). Because $V_{\mathrm{sys}}(h) \supseteq V(P)$ is independent in $H_h$, the prefix $\gamma[u \to p'] \subseteq H_h \subseteq X - E(P)$ has length $\ge 2$, avoids $E(P)$, and joins two distinct vertices of $V(P)$ with all internal vertices outside $V(P)$, so `(A2a)` gives $|E(\gamma)| \ge |E(\gamma[u \to p'])| \ge D_* + 2$.
2. **Proof of `(IV.5)`:**
   - *Lower bound $\ge D_*$:* Pick any $X \in \mathcal{S}_h$ with $u \in V(P)$ (via `(M1)`), and let $e_j := e_j(X) \in \partial L_j \subset I_{\mathrm{iso}}(X) \subseteq T_P(X)$ be the endpoint of $L_j$ adjacent to $b_j$. Since $H_h \subseteq X$ and $b_j e_j \in E(X)$, the triangle inequality in $X$ and `(A2b)` yield
     $$
     \operatorname{dist}_{H_h}(u, b_j) + 1 \ge \operatorname{dist}_X(u, b_j) + 1 \ge \operatorname{dist}_X(u, e_j) \ge D_* + 1,
     $$
     hence $\operatorname{dist}_{H_h}(u, b_j) \ge D_*$.
   - *Uniqueness at equality:* Suppose for contradiction that some $u \in U_h \setminus \{s_j\}$ satisfies $\operatorname{dist}_{H_h}(u, b_j) = D_*$, witnessed by a shortest path $R' \subseteq H_h$ of length $D_*$ from $u$ to $b_j$. By `(M1)`, choose $X \in \mathcal{S}_h$ with **both** $u, s_j \in V(P)$, and let $e_j := e_j(X) \in \partial L_j \subset I_{\mathrm{iso}}(X)$ be the endpoint of $L_j$ adjacent to $b_j$ in $X$. Note $e_j \in U_h \setminus V(P)$, so $e_j \notin \{u, s_j, b_j\}$.
     - Because all internal vertices of $R_j$ lie outside $V_{\mathrm{sys}}(h) \ni e_j$, $R_j + b_j e_j$ is a simple path of length $D_* + 1$ in $X$ from $s_j \in V(P)$ to $e_j \in I_{\mathrm{iso}}(X)$ ending with $b_j e_j$.
     - Also $e_j \notin V(R')$: otherwise the prefix of $R'$ from $u$ to $e_j$ in $H_h$ has length $\le D_* - 1 < D_* + 2$, contradicting `(IV.4)`. Hence $R' + b_j e_j$ is also a simple path of length $D_* + 1$ in $X$ from $u \in V(P)$ to $e_j \in I_{\mathrm{iso}}(X)$ ending with the **same** edge $b_j e_j$.
     Since $u \ne s_j$ are distinct vertices of $V(P)$, this directly contradicts General Directional Uniqueness (Theorem 1.4)!
3. **Proof of `(IV.6)`:** The bound holds trivially if $\operatorname{dist}_{H_h}(x, t) = +\infty$. If $x \in B_h$, this is invariant `(M2)`. If $x \in U_h$, choose $X \in \mathcal{S}_h$ with $x \in V(P)$ (via `(M1)`): since $t \in T_h \subseteq I_{\mathrm{iso}}(X) \subseteq T_P(X)$ and $H_h \subseteq X$, `(A2b)` gives $\operatorname{dist}_{H_h}(x, t) \ge \operatorname{dist}_X(x, t) \ge D_* + 1$. $\square$

#### 3.3. Base case ($h = 1$)

By `(A4)`, there exists a minimizing witness $(X_0, P_0, u_0, c_0)$ achieving $D_* \ge 3$ with $c_0 \in I_{\mathrm{iso}}(X_0)$, $u_0 \in B_r(P_0)$ ($a := x_r \in V(P_0)$), and shortest path $R_0 = (c_0, c_1, z_2, \dots, u_0) \subseteq K_{P_0}$ of length $D_*$ (forming $\Gamma_0 = (a, u_0, \dots, z_2, c_1, c_0)$ of length $D_* + 1$ in $X_0$). Apply **Theorem 1** to $(X_0, P_0, a, c_0, \Gamma_0)$ to obtain $L_1 := L_4 = (c_0, c_1, c_2, c_3, c_4)$, $V_0 = V(P_0) \sqcup V(L_1)$, $H_1 := X_0 - E(P_0) - E(L_1)$, $\mathcal{Q}_{\mathrm{ext}} := \mathcal{B}_3(X_0) \setminus \{P_0\}$, and $R_1 := (a, u_0, \dots, z_2, c_1) \subseteq H_1$. Set:
- $b_1 := c_1$, $s_1 := a$, $U_1 := V_0 \setminus \{b_1\} = V(P_0) \sqcup \{c_0, c_2, c_3, c_4\}$ ($|U_1| = 8 = 4 + 4 \cdot 1$);
- $\mathcal{S}_1 := \{Y(P'; L') \in \operatorname{supp}(\tilde{f}) : \text{Type }\mathrm{01}\text{ states of Theorem 1.3 on } V_0\}$ (where $V(P') = \{s_1\} \cup A$ for $A \in \binom{U_1 \setminus \{s_1\}}{3}$ and $b_1$ lies at position $1$ or $3$ of $L'$).

Verify all six axioms of $\mathcal{E}_1$:
- Axioms 1–4 hold directly by Theorem 1.1–1.3 (with $T_1 = I_{\mathrm{iso}}(X_0) \setminus \{c_0, c_4\}$).
- **Axiom 5 `(M1)`:** Given any two distinct vertices $u, v \in U_1$, since $|U_1 \setminus \{s_1\}| = 7 \ge 3$, there exists a $3$-subset $A \subseteq U_1 \setminus \{s_1\}$ containing $\{u, v\} \setminus \{s_1\}$ (size $1$ or $2$); then $S = \{s_1\} \cup A \supseteq \{u, v\}$ occurs as $V(P')$ in supported Type-`01` states of $\mathcal{S}_1$ by Theorem 1.3.
- **Axiom 6 `(M2)`:** Pick any **Type-`10`** supported graph $X^{\mathrm{flip}} = H_1 + Q' + L' \in \operatorname{supp}(\tilde{f})$ from Theorem 1.3 (which places $b_1 \in V(Q')$ on the active short bridge $Q'$). Since $H_1 \subseteq X^{\mathrm{flip}}$ and $T_1 = I_{\mathrm{iso}}(X_0) \setminus \{c_0, c_4\} \subseteq I_{\mathrm{iso}}(X^{\mathrm{flip}}) \subseteq T_{Q'}(X^{\mathrm{flip}})$, `(A2b)` in $(X^{\mathrm{flip}}, Q')$ gives $\operatorname{dist}_{H_1}(b_1, t) \ge \operatorname{dist}_{X^{\mathrm{flip}}}(b_1, t) \ge D_* + 1$ for every $t \in T_1$.

Thus a $1$-stage exchange system $\mathcal{E}_1$ exists.

#### 3.4. Inductive extension ($h \to h + 1$)

Assume an $h$-stage exchange system $\mathcal{E}_h$ exists for some $h \ge 1$. We construct an $(h + 1)$-stage exchange system $\mathcal{E}_{h + 1}$ in four steps.

##### Step A: An unused mobile source $u$ generates a new isolated minimizing contact $\Gamma \subseteq H_h$
1. Because $|U_h| = 4 + 4h > h \ge |\{s_1, \dots, s_h\}|$, choose an unused mobile vertex
   $$
   u \in U_h \setminus \{s_1, \dots, s_h\}.
   $$
2. Since $u \ne s_1$, by `(M1)` there exists a supported state $X = H_h + P + L_1 + \dots + L_h \in \mathcal{S}_h$ whose active short bridge $P$ contains **both** $u$ and $s_1$.
3. In $X$, let $e_1 := e_1(X) \in \partial L_1 \subset I_{\mathrm{iso}}(X)$ be the endpoint of $L_1$ adjacent to $b_1$. Because all internal vertices of $R_1$ lie outside $V_{\mathrm{sys}}(h) \ni e_1$, the path $R_1 + b_1 e_1 \subseteq X$ is a simple path of length $D_* + 1$ from $s_1 \in V(P)$ to $e_1 \in I_{\mathrm{iso}}(X)$. Thus $m_X(s_1) \ge 1$.
4. By **Theorem 2 (Endpoint-Balance Lemma)** applied to $(X, P)$, $m_X(u) = m_X(s_1) \ge 1$. Pick a simple path
   $$
   \Gamma = (u = p_0, p_1, \dots, p_{D_*} = y, p_{D_* + 1} = v) \subseteq X
   $$
   of length $D_* + 1$ from $u \in V(P)$ to an isolated minimum vertex $v \in I_{\mathrm{iso}}(X)$.
5. **First-hit exclusion ($V(\Gamma) \cap V_{\mathrm{sys}}(h) = \{u\}$, $v \in T_h$, and $\Gamma \subseteq H_h$):**
   By Lemma 1.1, $V(\Gamma) \cap U_{\mathrm{br}}(X) = \{u\}$, so $V(\Gamma) \cap U_{\mathrm{ext}} = \varnothing$ and $V(\Gamma) \cap V(P) = \{u\}$. Suppose for contradiction that $\Gamma$ meets $V_{\mathrm{sys}}(h) \setminus \{u\}$, and let $r \in \{1, \dots, D_* + 1\}$ be the **smallest** index with $p_r \in V_{\mathrm{sys}}(h) \setminus \{u\}$.
   - We cannot have $r = 1$: $p_1 \notin V(P)$, $u \in V(P)$ is disjoint from $V(L_1) \cup \dots \cup V(L_h)$ (so $u p_1 \notin E(P) \cup \bigcup_{j=1}^h E(L_j)$), and $V_{\mathrm{sys}}(h)$ is independent in $H_h$ (so $u p_1 \notin E(H_h)$).
   - Thus $r \ge 2$, and since $p_1, \dots, p_{r - 1} \notin V_{\mathrm{sys}}(h)$, no edge of the prefix $\Gamma[0 \dots r] = (u = p_0, p_1, \dots, p_r)$ has both endpoints in $V_{\mathrm{sys}}(h)$; hence $\Gamma[0 \dots r] \subseteq H_h$.
   - If $p_r \in U_h \setminus \{u\}$, then $\operatorname{dist}_{H_h}(u, p_r) \le r \le D_* + 1 < D_* + 2$, contradicting `(IV.4)`.
   - If $p_r = b_j \in B_h$, then $r \ne D_* + 1$ (since $p_{D_* + 1} = v \in M(X)$ has degree $\delta$ while $d_X(b_j) = \delta + 1$), so $r \le D_*$, giving $\operatorname{dist}_{H_h}(u, b_j) \le D_*$; by `(IV.5)`, this forces $\operatorname{dist}_{H_h}(u, b_j) = D_*$ and $u = s_j$, contradicting $u \notin \{s_1, \dots, s_h\}$!

   Therefore $V(\Gamma) \cap V_{\mathrm{sys}}(h) = \{u\}$. In particular $v \notin V_{\mathrm{sys}}(h)$ (hence **$v \in I_{\mathrm{iso}}(X) \setminus U_h = T_h$**), no edge of $\Gamma$ has both endpoints in $V_{\mathrm{sys}}(h)$ (so **$\Gamma \subseteq H_h$**), and $R_{\mathrm{new}} := \Gamma - v = (u, p_1, \dots, p_{D_* - 1}, y) \subseteq H_h$ has length $D_*$ with all internal vertices and $y$ in $V \setminus (V_{\mathrm{sys}}(h) \cup U_{\mathrm{ext}})$.

##### Step B: The forced $4$-path $L_{h + 1}$ is completely disjoint from $V_{\mathrm{sys}}(h)$ and consumes two unused minima $v, v' \in T_h$
Apply **Theorem 1** to $(X, P, u, v, \Gamma)$ to obtain the unique induced replacement $4$-path
$$
L_{h + 1} = (v, y, z, w, v') \subseteq K_P(X)
$$
disjoint from $V(P) \cup U_{\mathrm{ext}}$, with $v' \in I_{\mathrm{iso}}(X) \setminus \{v\}$ and $V(R_{\mathrm{new}}) \cap V(L_{h + 1}) = \{y\}$.
1. **$y, z, w \notin V_{\mathrm{sys}}(h)$:** Suppose for contradiction $\{y, z, w\} \cap V_{\mathrm{sys}}(h) \ne \varnothing$, and let $q$ be the **first** vertex along $(v, y, z, w)$ belonging to $V_{\mathrm{sys}}(h)$. Since $v \in T_h$ lies outside $V_{\mathrm{sys}}(h)$, every vertex strictly before $q$ lies outside $V_{\mathrm{sys}}(h)$, so no edge of the prefix $(v \to q)$ has both endpoints in $V_{\mathrm{sys}}(h)$; hence $(v \to q) \subseteq H_h$ has length $\le 3 < 4 \le D_* + 1$, giving $\operatorname{dist}_{H_h}(q, v) \le 3 < D_* + 1$ and contradicting `(IV.6)`!
2. **$E(L_{h + 1}) \subseteq E(H_h)$:** Because $v, y, z, w \notin V_{\mathrm{sys}}(h)$, every one of the four edges $vy, yz, zw, wv'$ has at least one endpoint outside $V_{\mathrm{sys}}(h)$ and therefore cannot belong to $E(P) \cup \bigcup_{j=1}^h E(L_j)$; thus $L_{h + 1} \subseteq H_h$.
3. **$v' \notin V_{\mathrm{sys}}(h)$ (hence $v' \in T_h \setminus \{v\}$):** Suppose for contradiction $v' \in V_{\mathrm{sys}}(h) = U_h \sqcup B_h$. Since $v' \in M(X)$ has degree $\delta$ in $X$ while every $b_j \in B_h$ has degree $\delta + 1$, necessarily $v' \in U_h$. Because $V(L_{h + 1}) \cap V(P) = \varnothing$ and $u \in V(P)$, we have $v' \ne u$.
   - *Case $D_* \ge 4$:* Since $L_{h + 1} \subseteq H_h$ joins $v' \in U_h$ to $v \in T_h$ with length $4 < 5 \le D_* + 1$, this directly contradicts `(IV.6)`.
   - *Boundary case $D_* = 3$:* Since $u, v' \in U_h$ are distinct, by `(M1)` there exists a supported state $X^* \in \mathcal{S}_h$ whose active short bridge $P^*$ contains **both** $u$ and $v'$. In $X^*$, we have $H_h \subseteq X^*$ and $v \in T_h \subseteq I_{\mathrm{iso}}(X^*)$. Consequently, $X^*$ contains **two** simple paths of length $4 = D_* + 1$ ending with the exact same edge $yv$ into the isolated minimum vertex $v \in I_{\mathrm{iso}}(X^*)$:
     $$
     \Gamma = R_{\mathrm{new}} + yv \quad (\text{from } u \in V(P^*) \text{ to } v), \qquad \text{and} \qquad (v', w, z, y, v) \quad (\text{from } v' \in V(P^*) \text{ to } v).
     $$
     Because $u \ne v'$, this contradicts **General Directional Uniqueness (Theorem 1.4)**!

   Therefore $v' \notin V_{\mathrm{sys}}(h)$, whence $v, v' \in T_h$ ($v \ne v'$) and **$V(L_{h + 1}) \cap V_{\mathrm{sys}}(h) = \varnothing$**.

##### Step C: Exterior independence and persistence of all designated contacts $R_1, \dots, R_{h + 1}$
Define:
- $b_{h + 1} := y$, $s_{h + 1} := u$, $R_{h + 1} := R_{\mathrm{new}}$;
- $U_{h + 1} := U_h \sqcup \{v, z, w, v'\}$ ($|U_{h + 1}| = 4 + 4(h + 1)$), $B_{h + 1} := B_h \sqcup \{y\}$, $V_{\mathrm{sys}}(h + 1) := V_{\mathrm{sys}}(h) \sqcup V(L_{h + 1})$;
- $H_{h + 1} := H_h - E(L_{h + 1})$ (with unchanged $\mathcal{Q}_{\mathrm{ext}}$ and $T_{h + 1} = T_h \setminus \{v, v'\}$).

For **every** $x \in V_{\mathrm{sys}}(h)$ and **every** $\ell \in V(L_{h + 1}) = \{v, y, z, w, v'\}$, if $\operatorname{dist}_{H_h}(x, \ell) = +\infty$ then `(6)` holds trivially; otherwise $x$, $\ell$, and the closer endpoint $t \in \{v, v'\}$ (satisfying $\operatorname{dist}_{H_h}(\ell, t) \le 2$ along $L_{h + 1} \subseteq H_h$) lie in the same connected component of $H_h$, so the triangle inequality $\operatorname{dist}_{H_h}(x, t) \le \operatorname{dist}_{H_h}(x, \ell) + 2 < \infty$ and `(IV.6)` (applied to $t \in \{v, v'\} \subset T_h$) yield
$$
\operatorname{dist}_{H_h}(x, \ell) \ge (D_* + 1) - 2 = D_* - 1 \ge 2. \tag{6}
$$
Two critical consequences follow immediately from `(6)`:
1. **Independence and degree-$k$ regularity of $V_{\mathrm{sys}}(h + 1)$ in $H_{h + 1}$:** Because $D_* - 1 \ge 2 > 1$, there are **zero** edges of $H_h$ between $V_{\mathrm{sys}}(h)$ and $V(L_{h + 1})$. Since $V_{\mathrm{sys}}(h)$ is independent in $H_h$ and $L_{h + 1}$ is chordless in $X$ (hence in $H_h$), **$V_{\mathrm{sys}}(h + 1)$ is independent in $H_{h + 1}$**; every vertex of $V_{\mathrm{sys}}(h)$ keeps its exact degree $k = \delta - 1$ in $H_{h + 1}$, and every vertex of $V(L_{h + 1})$ also has degree $k = \delta - 1$ in $H_{h + 1}$ ($v, v'$ drop from $\delta$ by $1$; $y, z, w$ drop from $\delta + 1$ by $2$). Since $E(L_{h + 1})$ touches no vertex outside $V(L_{h + 1})$, $U_{\mathrm{ext}}$ is untouched and disjoint from $V_{\mathrm{sys}}(h + 1)$, and $T_{h + 1} = (V_\delta(H_{h + 1}) \setminus V_{\mathrm{sys}}(h + 1)) \setminus \partial U_{\mathrm{ext}} = T_h \setminus \{v, v'\}$.
2. **Persistence of all old contacts $R_1, \dots, R_h$ and the new contact $R_{h + 1}$ in $H_{h + 1}$:** Fix any $j \in \{1, \dots, h\}$. If $R_j \subseteq H_h$ (length $D_*$ from $s_j \in V_{\mathrm{sys}}(h)$ to $b_j \in V_{\mathrm{sys}}(h)$) contained any vertex $\ell \in V(L_{h + 1})$, splitting $R_j$ at $\ell$ and applying `(6)` to both endpoints would give
   $$
   D_* = |E(R_j)| \ge \operatorname{dist}_{H_h}(s_j, \ell) + \operatorname{dist}_{H_h}(\ell, b_j) \ge 2(D_* - 1),
   $$
   forcing $D_* \le 2$, contradicting $D_* \ge 3$! Hence $V(R_j) \cap V(L_{h + 1}) = \varnothing$, so $R_j \subseteq H_{h + 1}$ with all internal vertices in $V \setminus (V_{\mathrm{sys}}(h + 1) \cup U_{\mathrm{ext}})$. Likewise, $R_{h + 1} = R_{\mathrm{new}} \subseteq H_h$ satisfies $V(R_{h + 1}) \cap V(L_{h + 1}) = \{y\}$ (Theorem 1.2) and avoids $V_{\mathrm{sys}}(h) \cup U_{\mathrm{ext}}$ internally (Step A), so $R_{h + 1} \subseteq H_{h + 1}$ with all internal vertices in $V \setminus (V_{\mathrm{sys}}(h + 1) \cup U_{\mathrm{ext}})$.

##### Step D: Definition of $\mathcal{S}_{h + 1}$ and preservation of `(M1)` and `(M2)`
Define $\mathcal{S}_{h + 1}$ to be the set of all graphs $Y \in \operatorname{supp}(\tilde{f})$ of the form `(5)` at stage $h + 1$, i.e. $Y = H_{h + 1} + P' + L'_1 + \dots + L'_h + L'_{h + 1}$ with $V(P') \subset U_{h + 1}$ ($|V(P')| = 4$) and each $L'_j$ a $5$-path on $\{b_j\} \sqcup W'_j$ ($W'_j \subset U_{h + 1}, |W'_j| = 4$) placing $b_j$ at position $1$ or $3$.

- **Inclusion $\mathcal{S}_h \subseteq \mathcal{S}_{h + 1}$:** Because $H_h = H_{h + 1} + L_{h + 1}$ (edge-disjoint) and $V(L_{h + 1}) = \{b_{h + 1}\} \sqcup \{v, z, w, v'\}$ is disjoint from $V_{\mathrm{sys}}(h)$ with $b_{h + 1} = y$ at position $1$, every old state $X_{\mathrm{old}} = H_h + P_{\mathrm{old}} + L_1^{\mathrm{old}} + \dots + L_h^{\mathrm{old}} \in \mathcal{S}_h$ is literally $H_{h + 1} + P_{\mathrm{old}} + L_1^{\mathrm{old}} + \dots + L_h^{\mathrm{old}} + L_{h + 1} \in \mathcal{S}_{h + 1}$.
- **Key Persistence Claim for Type-`01` moves from any old state containing $u$:** Let $X_{\mathrm{old}} = H_{h + 1} + P_{\mathrm{old}} + L_1^{\mathrm{old}} + \dots + L_h^{\mathrm{old}} + L_{h + 1} \in \mathcal{S}_h$ be **any** old state with $u \in V(P_{\mathrm{old}})$. Because $\Gamma = R_{h + 1} + yv \subseteq H_h \subseteq X_{\mathrm{old}}$ is a simple path of length $D_* + 1$ from $u \in V(P_{\mathrm{old}})$ to $v \in T_h \subseteq I_{\mathrm{iso}}(X_{\mathrm{old}})$, Theorem 1 applies to $(X_{\mathrm{old}}, P_{\mathrm{old}}, u, v, \Gamma)$. Moreover, inside $K_{P_{\mathrm{old}}}(X_{\mathrm{old}}) - vy$, the path $Q_{h + 1} := (y, z, w, v') \subseteq L_{h + 1} - vy$ already joins $y$ to $v' \in T_h \setminus \{v\} \subseteq I_{\mathrm{iso}}(X_{\mathrm{old}}) \setminus \{v\}$ at length $3$ (and $\operatorname{dist}_{K_{P_{\mathrm{old}}}(X_{\mathrm{old}}) - vy}(y, v') \ge 3$, else $v$ and $v'$ would be joined by a path of length $\le 3$ in $X_{\mathrm{old}}$, contradicting $v, v' \in I_{\mathrm{iso}}(X_{\mathrm{old}})$). By the uniqueness of the replacement $3$-bridge in Theorem 1.1, Theorem 1 selects the **exact same** $4$-path $L_{h + 1}$ on $X_{\mathrm{old}}$! Its $9$-vertex fixed exterior is $X_{\mathrm{old}} - E(P_{\mathrm{old}}) - E(L_{h + 1}) = H_{h + 1} + L_1^{\mathrm{old}} + \dots + L_h^{\mathrm{old}}$, so **every Type-`01` state** $Y(P'; L'_{h + 1})$ produced by Theorem 1.3 on $V(P_{\mathrm{old}}) \sqcup V(L_{h + 1})$ has the form
  $$
  Y(P'; L'_{h + 1}) = H_{h + 1} + P' + L_1^{\mathrm{old}} + \dots + L_h^{\mathrm{old}} + L'_{h + 1} \in \mathcal{S}_{h + 1},
  $$
  where $V(P') = \{u\} \cup A$ for **any** $3$-subset $A \subset (V(P_{\mathrm{old}}) \setminus \{u\}) \sqcup \{v, z, w, v'\}$.
- **Verification of `(M1)` on $U_{h + 1} = U_h \sqcup \{v, z, w, v'\}$:** Let $p, q \in U_{h + 1}$ be distinct.
  1. *Old-old ($p, q \in U_h$):* By `(M1)` at stage $h$, some $X_{\mathrm{old}} \in \mathcal{S}_h \subseteq \mathcal{S}_{h + 1}$ places $p, q \in V(P_{\mathrm{old}})$.
  2. *New-new ($p, q \in \{v, z, w, v'\}$):* Applying the Key Persistence Claim to $X \in \mathcal{S}_h$ (which has $u \in V(P)$) with any $3$-subset $A \subset (V(P) \setminus \{u\}) \sqcup \{v, z, w, v'\}$ containing $\{p, q\}$ yields $Y \in \mathcal{S}_{h + 1}$ with $p, q \in V(P')$.
  3. *Old-new ($p \in U_h, q \in \{v, z, w, v'\}$):* If $p = u$, apply the Key Persistence Claim to $X$ with any $3$-subset $A$ containing $q$ to place $\{u, q\} \subset V(P')$. If $p \in U_h \setminus \{u\}$, use `(M1)` at stage $h$ to pick $X_{\mathrm{old}} \in \mathcal{S}_h$ with **both** $u, p \in V(P_{\mathrm{old}})$, and apply the Key Persistence Claim to $X_{\mathrm{old}}$ with any $3$-subset $A \subset (V(P_{\mathrm{old}}) \setminus \{u\}) \sqcup \{v, z, w, v'\}$ containing $\{p, q\}$ to yield $Y \in \mathcal{S}_{h + 1}$ with $p, q \in V(P')$.
- **Verification of `(M2)` at stage $h + 1$:** For $1 \le j \le h$, since $H_{h + 1} \subseteq H_h$ and $T_{h + 1} \subseteq T_h$, $\operatorname{dist}_{H_{h + 1}}(b_j, t) \ge \operatorname{dist}_{H_h}(b_j, t) \ge D_* + 1$ for all $t \in T_{h + 1}$. For $j = h + 1$ ($b_{h + 1} = y$), apply Theorem 1.3 to $(X, P, u, v, \Gamma)$ to obtain a **Type-`10`** supported graph $X^{\mathrm{flip}} = (X - E(P) - E(L_{h + 1})) + Q_{h + 1} + L' \in \operatorname{supp}(\tilde{f})$ having $Q_{h + 1} = (y, z, w, v') \in \mathcal{B}_3(X^{\mathrm{flip}})$. Because $H_{h + 1} \subseteq X - E(P) - E(L_{h + 1}) \subseteq X^{\mathrm{flip}}$ and every $t \in T_{h + 1} = T_h \setminus \{v, v'\}$ belongs to $I_{\mathrm{iso}}(X^{\mathrm{flip}}) \subseteq T_{Q_{h + 1}}(X^{\mathrm{flip}})$, `(A2b)` in $(X^{\mathrm{flip}}, Q_{h + 1})$ yields $\operatorname{dist}_{H_{h + 1}}(y, t) \ge \operatorname{dist}_{X^{\mathrm{flip}}}(y, t) \ge D_* + 1$ for every $t \in T_{h + 1}$.

Thus $\mathcal{E}_{h + 1}$ is a valid $(h + 1)$-stage exchange system!

#### 3.5. Infinite-growth contradiction

By induction from §3.3 and §3.4, an $h$-stage exchange system $\mathcal{E}_h$ exists for **every** integer $h \ge 1$, forcing
$$
|V(G)| \ge |V_{\mathrm{sys}}(h)| = 4 + 5h \qquad (\forall\, h \ge 1),
$$
contradicting the finiteness of $V(G)$! This completes the proof of Theorem 3. $\square$

---

### Step 4. Proof of Theorem 4 (Complete Unconditional Closure of Regime 1)

Let $G$ be any connected finite simple graph with $m = |E(G)| \ge 4$ whose vertex degrees all belong to $\{\delta, \delta + 1\}$ for some integer $\delta \ge 1$, and suppose $H$ is a finite simple graph with $\mathcal{ED}(H) = \mathcal{ED}(G)$.
1. **Common degree histogram (Kelly's Lemma):** Since $G$ is connected and $m \ge 4$, $G$ is isolate-free, so `MINPATH_PARITY_ERC.md` Step 1 shows that $H$ is isolate-free with the exact same $|V|, m$, and degree histogram as $G$.
2. **Regular graphs ($V_\delta(G) = \varnothing$ or $V_{\delta + 1}(G) = \varnothing$):** Then both $G$ and $H$ are $r$-regular for a single integer $r \ge 2$ (as $G$ is connected with $m \ge 4$). Pick any card $C \in \mathcal{ED}(G) = \mathcal{ED}(H)$; $C$ has precisely two vertices $u, v$ of degree $r - 1$ and all remaining vertices of degree $r$, forcing $G \cong C + uv \cong H$.
3. **Strictly $\{1, 2\}$-bidegreed graphs ($\delta = 1$, $M(G) \ne \varnothing$, $L(G) \ne \varnothing$):** Because $G$ is connected with degrees in $\{1, 2\}$ and not $2$-regular, $G$ is the path $P_{m + 1}$ ($|M(G)| = 2$, $\rho(G) = m \ge 4 < \infty$), which is unconditionally edge-reconstructible by `MINPATH_PARITY_ERC.md` Corollary 1 (and directly since $P_{m + 1}$ is the unique graph with degree histogram $\{1^2, 2^{m - 1}\}$ producing a card $P_m + K_1$ with no cycle component).
4. **Strictly $\{\delta, \delta + 1\}$-bidegreed graphs with $\delta \ge 2$:** Suppose for contradiction $H \not\cong G$. As in `RECTANGULAR_MINBRIDGE_FIBERS_ERC.md` §1, $H$ is connected (since $\delta \ge 2 \implies m \ge |V|$, so $G$ has a cycle edge yielding a connected card). By `PARTIAL_PURE_AND_BIDEGREED_ERC.md` Theorem B (and `MINPATH_PARITY_ERC.md` Theorem & Cor. 1), $M(G)$ is independent, $q = |M(G)| \ge \delta + 1 \ge 3$, and $\rho := \rho(G) = \rho(H) \ge 3$ is odd (closing $q \le \delta$, $\rho \in \{1, 2\}$, and all even $\rho$). By `TWO_PATH_EXCHANGE_ERC.md` Theorem 1.1 (`(SPS)`), all odd $\rho \ge 5$ vanish, forcing $\rho = 3$. By `GLOBAL_CONTRACTION_AND_GENERAL_WALLS_ERC.md` Theorem 3.1 (and `TWO_PATH_EXCHANGE_ERC.md` Lemma 3.1), $\mu_3(G) = \mu_3(H) \ge 1$. Companion Paper #22 (`REGIME1_DISJOINT_BRIDGES_AND_CDIST_ERC.md`) establishes `(A1)`–`(A4)`, and Theorem 3 above rules out every such rival pair — contradiction!

Hence $H \cong G$ unconditionally. $\square$

---

## 4. Independent Finite Verification Audits (`exp46` and `exp47`)

Although every proof in §3 is 100% computer-free, we executed both finite falsification tests requested in Design Note (Round 6) §IX to verify every algebraic, combinatorial, and metric hinge independently:

1. **`exp46_multibridge_master_audit.py` (Multi-bridge `(MASTER)` exterior-completion audit under the weak `(A3)` bound $\operatorname{dist}(P, Q) \ge D_* + 1$):**
   - **Test 1 (Zero-circularity $Z''$ audit):** Verified across $D_* \in \{3, 4, 5, 10\}$ and every possible first-hit vertex $q \in \{c_1, c_2, c_3, c_4\}$ along $\Gamma - c_0$ that the prefix $(x_0 \to q)$ avoids $\{c_0 c_1, c_1 c_2\}$ and violates `(A3)` ($\le D_* < D_* + 1$), killing every exterior completion of $Z''$ prior to `(MASTER)`.
   - **Test 2 (Full augmented $9$-vertex + $E_{\mathrm{ext}}$ exterior-bridge linear systems):** Augmented the full $7{,}560$-variable $S_4$-reduced `Psi(S; L)` system (and separately the $630$-variable directed coupling system over exact $\mathbb{Q}$) by $E_{\mathrm{ext}} \in \{1, 2\}$ exterior short $3$-bridges ($630$ and $1{,}260$ explicit exterior completion variables across all $315$ card types):
     - Exact partition of all $315$ card types killed solely by `(A2a)`, `(A2b)`, and weak `(A3)` ($\ge D_* + 1$): **$105$ by `(A2a)` + $70$ by `(A2b)` + $140$ by `(A3)` = $315 / 315$** for every $D_* \in \{3, 4, 5\}$.
     - Full $\mathbb{F}_p$-rank ($p = 10^9 + 7$) on $8{,}190$ vars ($E_{\mathrm{ext}} = 1$) and $8{,}820$ vars ($E_{\mathrm{ext}} = 2$), AND exact $\mathbb{Q}$-nullspace on $1{,}260$ vars ($E_{\mathrm{ext}} = 1$) and $1{,}890$ vars ($E_{\mathrm{ext}} = 2$): **all $630/630$ and $1{,}260/1{,}260$ exterior variables identically $0$**, exact nullity cascade **`315 -> 1 -> 0`** (`(MASTER)` $\to$ `BKG(7, 3)` $\to$ Directional Uniqueness) preserved identically!
     - **Negative controls:** Dropping route $R$ leaves $0/630$ exterior vars killed and inflates `(MASTER)` nullity from $315$ to **$945$**; keeping $R$ while relaxing `(A3)` from $D_* + 1$ to $D_*$ kills only $350/630$ exterior vars and inflates the cascade from `315 -> 1 -> 0` to **`595 -> 210 -> 209`**, confirming both sufficiency and sharpness of weak `(A3)`.

2. **`exp47_exchange_system_growth.py` (Exchange-system reachability & Z3 metric feasibility audit):**
   - **Part A (Abstract Type-`01` reachability for $h = 1, 2, 3, 4$):**
     - Exact full BFS at $h = 1$ ($|U_1| = 8$) and $h = 2$ ($|U_2| = 12$, both sibling sources $[0, 1]$ and chained sources $[0, 4]$): every reachable state satisfies the strict invariant $P \cap \{s_1, \dots, s_h\} \ne \varnothing$, so **full $4$-subset reachability fails** ($35/70$ at $h = 1$; $285/495$ at $h = 2$) and **even full state reachability restricted to $P \cap \{s_1, s_2\} \ne \varnothing$ fails** ($11{,}550 / 19{,}950$ reachable states at $h = 2$), whereas **pairwise mobility `(M1)` holds $100\%$** ($28/28$ at $h = 1$; $66/66$ at $h = 2$).
     - Explicit move-sequence replay of Step D's inductive proof across star, deep-chain, and mixed source topologies for $h = 1, 2, 3, 4$: **ALL $28/28$, $66/66$, $120/120$, and $190/190$ pairs** reach $P$ legally in at most $h$ moves, while at least $\binom{4 + 3h}{4} \in \{35, 210, 715, 1820\}$ $4$-subsets remain strictly unreachable!
   - **Part B (Exact Z3 integer feasibility audit of `(IV.4)`–`(IV.8)` at $D_* \in \{2, 3, 4, 5\}$):**
     - At $D_* = 3$: Audit 1 (Step A contact hits $V_{\mathrm{sys}}(h) \setminus \{u\}$) = **UNSAT**; Audit 2 (Step B $y, z, w \in V_{\mathrm{sys}}(h)$) = **UNSAT**; Audit 3a ($v' \in U_h$ from `(IV.6)` alone) = **SAT** (confirming $D_* = 3$ genuinely needs Directional Uniqueness!), Audit 3b ($v' \in U_h$ with `(IV.6)` + Directional Uniqueness) = **UNSAT**; Audit 4a ($H_h$-edge $V_{\mathrm{sys}}(h)$–$V(L_{h+1})$) = **UNSAT**; Audit 4b (old contact $R_j$ intersects $V(L_{h+1})$) = **UNSAT**.
     - At $D_* \in \{4, 5\}$: ALL six audits (including Audit 3a without Directional Uniqueness) = **UNSAT**.
     - Negative control at $D_* = 2$ (excluded by `(A1)`): Audits 2, 3a, 3b, 4a, 4b all turn **SAT**, certifying that $D_* \ge 3$ (from Paper #22's elimination of $C_{\mathrm{dist}}$) is sharp and indispensable for Step B and Step C!

---

## 5. Scope Boundary: Transfer to Box 1 Signed High Cores

To keep the distinction between two-orbit ERC rival measures and arbitrary real signed high-core kernels $F_C$ (`STAR_FIBER_ERC.md` Corollary 4) strictly explicit:
- **Theorem 1** (disjoint $(3, 4)$-path exchange, `(MASTER)` exterior exclusion, $BKG(7, 3)$ seven-site mobility, and General Directional Uniqueness) is purely linear/local: it transfers verbatim to any real signed kernel satisfying `(SK)` with common $\mu_3$, `(A1)`–`(A4)`, and the ternary contraction sign-cancellation (or, more generally, whenever $Z_0$ has a unique opposite-sign endpoint completion).
- **Theorem 2 (Endpoint-Balance Lemma)** genuinely relies on the **two-orbit** hypothesis ($\tilde{f}(Y_\sigma) = \tilde{f}(X) \ne 0 \implies Y_\sigma \cong X \implies \Psi(Y_\sigma) = \Psi(X)$). Consequently, **Theorem 3** closes **all two-orbit Regime 1 ERC rival pairs unconditionally**, whereas arbitrary non-$\operatorname{Sym}(V)$-invariant Box 1 signed high-core kernels at $\rho = 3$ require off-fiber `(RB)` / support-implication methods (Design Note (Round 6) Priority 2, §V) rather than Endpoint Balance.
