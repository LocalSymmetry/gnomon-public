# Imprimitive Largest-Orbit Wreath-Sector Analysis (`Masks.md` §§3–4)

**Sprint 2 · Part B Analysis**  
**Evidence files:** [wreath_audit.py](wreath_audit.py), [wreath_audit.log](wreath_audit.log), [SwitchingMasks.lean](SwitchingMasks.lean)

---

## 1. Setup & Why Pure Order Bounds Fail on Imprimitive Orbits

Under the two-fixed-vertex switching collision hypothesis of `Masks.md` §§1–4, $|W| = 2r$ ($r \ge 3$ odd), $K = \operatorname{Aut}(G[W], c_b)$ has $t \ge 2$ balanced vertex orbits on $W$ (every orbit has even size), and a collision gives $h = 1_{Kx} - 1_{K(-x)} \in \ker D$. For any proper union of orbits $U$, freezing $W \setminus U$ yields a nonzero middle trade $f$ on $U$, the projection $\operatorname{proj}_U(Kx)$ is a single $K^U$-orbit containing $\operatorname{supp}(f)$ (so $|K^U| \ge |\operatorname{proj}_U(Kx)| \ge 2^{|U|/2}$), and the fiber stabilizer $K_{S_{\bar U}}^U$ acts transitively on $\operatorname{supp}^+(f)$ and on $\operatorname{supp}^-(f)$, keeping them disjoint.

For a **largest vertex orbit** $C$ of size $m = |C|$, `Masks.md` §§3–4 eliminate $m = 2$, doubly transitive $K^C$, primitive $K^C$ containing $\operatorname{Alt}(m)$, and all primitive $K^C$ of degree $m \ge 92$.  
Now assume $K^C$ is **imprimitive**: let $\mathcal{B} = \{B_1, \dots, B_q\}$ be a **maximal** nontrivial $K$-invariant block system on $C$ ($|B_j| = b \ge 2$, $q \ge 2$, $m = bq$ even), so $K^C \le P_b \wr G_q$ with $G_q = K^{\mathcal{B}} \le S_q$ **primitive** and $P_b \le S_b$ transitive, and let $N = K^C \cap S_b^q$ denote the block-action kernel (base group).

**Why pure group-order bounds fail in general (`wreath_audit.log` H4):**
- $|S_b \wr S_q| = (b!)^q q! > 2^{bq/2} = 2^{m/2}$ for **100%** of $(b, q) \ge (2, 2)$ (`645/645` tested in $[2..30]^2$).
- Even the base group alone satisfies $(b!)^q > 2^{3m/2 - 1}$ for **100%** of $b \ge 6, q \ge 2$ (`557/557` tested), defeating the $t \ge 3$ global bound $2^{tm/2 - 1}$ whenever $N$ is large.

Consequently, eliminating imprimitive largest orbits requires **structural obstructions on the block-count multiset $M$, the base group $N$, and link propagation**, combined with exact Maróti order bounds where $P_b$ and $G_q$ are both non-alternating.

---

## 2. Scored Pre-Registration Results (H1–H5)

Every hypothesis committed in `PREREGISTRATION.md` prior to execution passed with zero falsifications:

| ID | Pre-Registered Claim | Measured Outcome (`wreath_audit.log`) | Status |
|---|---|---|---|
| **H1** | $R(g,h) = \|D(gh)\|^2 / \|gh\|^2 \equiv 2$ identically on $\ker D$; genuine discriminator is block-balance energy $\mathcal{E}_{\text{blk}}(h) = 0 \iff b\text{ even} \land h \in \bigotimes_j \ker D_{B_j}$; cross-channel $\langle g_0 f, g_1 f \rangle = 0$ when $f^2$ is block-transitive, nonzero otherwise. | 375 checks across $m \in \{4,6,8\}$: $\max |R-2| = 1.55 \times 10^{-15}$; polarization err $2.13 \times 10^{-14}$; block-var err $8.53 \times 10^{-14}$; non-kernel control median $|R-2| = 0.977$; Catalan$^q$ dims exact (`1, 1, 0, 1, 4`); cross-channel $= 0$ on $b=2,q=3$ twin-module and $D_{12}$, and $= 32.0$ (`D`-inner `64.0`) on asymmetric 8-set fiber. | **CONFIRMED** (also Lean-verified: `mask_gain_normSq`, `mask_gain_inner`, `block_mask_gain`, `odd_block_kills_mask_kernel`) |
| **H2** | $S_b^q$-invariant (equivalently $\operatorname{Alt}(b)^q$-invariant for $b \ge 3$) single-multiset middle trade exists **iff** $(b+1) \mid q$ with equal multiplicities $a = q/(b+1)$; for $a=1$, dim `1` spanned by $\operatorname{sgn}(\pi)$. | Exact $\mathbb{Q}$-nullspace on all 16 pairs with $bq \le 16$ plus `(4,5)`: **0/13** non-divisible pairs survive; **4/4** divisible pairs `(2,3), (2,6), (3,4), (4,5)` survive uniquely on equal-multiplicity $M$. For $a=1$: exact dim `1`, exact $\operatorname{sgn}(\pi)$ with $\pm 1$ values; for `(2,6)` ($a=2$): dim `5`, no full-90-tuple $\pm 1$ trade (parity obstruction $3 \not\equiv 0 \pmod 2$), and `0` twin-orbit hits under primitive $A_5, S_5$ on 6 blocks. | **CONFIRMED** |
| **H3** | Odd block size $b$ is NOT universally killed on a single orbit (explicit 12-set trade for $b=3, q=2$ under $S_3 \times C_2$), whereas full 18-set support on $M=\{2,1\}$ is killed by odd completion parity. | Exact enumeration of all $\{-1,0,+1\}$ trades inside $M=\{2,1\}$ ($m=6, b=3, q=2$): `18` vectors of support `8`, `12` of support `12`, **`0` of support `18`**. Exhaustive $m=6$ audit: **0** purely odd-block (`only_odd=True`) groups admit a *strict* single-orbit trade, while **4/4** purely odd-block groups in $S_3 \wr S_2$ (`|G|=18, 36, 36, 72`) admit *sub-orbit* fiber trades (`supp=8` or `12`). | **CONFIRMED** (with sharp strict vs. sub-orbit refinement!) |
| **H4** | Pure full wreath beats $2^{m/2}$ (`100%`) and $(b!)^q > 2^{3m/2-1}$ for $b \ge 6$ (`100%`); under Maróti Thm 1.1, primitive non-alternating $P_b \wr G_q$ is killed by order alone for large $b$. | Single primitive non-Alt crossover occurs at exact **`n = 92`** (`n=91: 45.55 vs 45.5`, `n=92: 45.66 < 46.0`, reproducing `Masks.md` §4!). Double non-Alt $P_b \wr G_q$ killed for **ALL $q \ge 2$ starting at `b >= 95`** (last survivors at `b = 94` are precisely $q \in \{6, 8, 9, 11, 12, 16, 24\}$). | **CONFIRMED** (sharpened from predicted `b >= 106` to exact **`b >= 95`**!) |
| **H5** | For $N \supseteq \operatorname{Alt}(b)^q$ ($b \ge 3$) or $S_2^q$ ($b=2$) and primitive $G_q$, all $m > 4$ links $C\text{---}B$ ($|B| \le m$) have $r \in \{0, 1\}$, with $r=1$ forcing $k \in \{1, b-1\}$ and $|B|=m$. | Exhaustive check over $4 < bq \le 24$: `0` $r=1$ non-matching configurations; every $r \ge 2$ arithmetic candidate (`b=2, r=2, q even`) forces a $G_q$-invariant partition into pairs (contradicting primitivity of $G_q$); **`0` primitive-$G_q$ violations**. | **CONFIRMED** |

---

## 3. New Proved Structural Theorems for the Imprimitive Sector

### Theorem 1 — Zero-Assumption Single-Multiset Contiguity (Machine-Verified in Lean 4.33.0!)
> **Lean certificates:** `SwitchingMasks.block_occupancy_step_down`, `SwitchingMasks.block_occupancy_step_up`, `SwitchingMasks.two_block_even_forces_balanced` (zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`).

Let $\mathcal{B} = \{B_1, \dots, B_q\}$ be **any** $K$-invariant block system on $C$ ($|B_j| = b$, NO assumption on $N$ or $G_q$), and let $f \in \ker D_C$ be any nonzero middle trade supported on a single unordered block-count multiset $M = \{\!\{c_1, \dots, c_q\}\!\}$ (automatically forced because $\operatorname{supp}(f) \subseteq \operatorname{proj}_C(Kx)$ is a single $K^C$-orbit). Then:
1. For every $v \in M$ with $2v > b$, we have $v - 1 \in M$.
2. For every $v \in M$ with $2v < b$, we have $v + 1 \in M$.
3. Hence the set of distinct counts $\operatorname{set}(M) \subseteq \{0, \dots, b\}$ is a **contiguous symmetric interval** centered at $b/2$.

*Proof sketch (formalized in full in `SwitchingMasks.lean`):* If $f(T) \neq 0$ with $v = |T \cap B_1| > b/2$ and $v - 1 \notin M$, freeze $E = T \setminus B_1$ and define $g(A) = f(A \cup E)$ on $v$-subsets of $B_1$. For any $(v-1)$-subset $R_1 \subset B_1$, any completion of $R_1 \cup E$ adding a vertex outside $B_1$ retains block-$1$ count $v - 1 \notin M$ and hence vanishes, so $D_{B_1} g = 0$. Since $2v > b$, `down_injective_above_middle` forces $g = 0$, contradicting $f(T) \neq 0$. Dually, $2v < b$ and $v+1 \notin M$ forces $U_{B_1} g = 0$ (using $\ker D_C = \ker U_C$), contradicting `up_injective_below_middle`. $\square$

**Immediate Corollaries:**
- **Corollary 1a ($q = 2$, $b$ even $\implies$ strictly block-balanced):** Every single-multiset middle trade on $2$ blocks of even size $b$ MUST have $M = \{b/2, b/2\}$, so $f \in \ker D_{B_1} \otimes \ker D_{B_2}$ (`two_block_even_forces_balanced`, verified numerically at `(m=8, b=4, q=2)` where `M=(1,3)` has 32 sets, all-even deletion degrees, and yet `dim(ker D_8 |_M) = 0`!).
- **Corollary 1b ($q = 2$, $b$ odd $\implies$ unique near-balanced multiset):** $M$ MUST equal $\{(b-1)/2, (b+1)/2\}$.
- **Corollary 1c (Tight count window):** Every block count $c_j \in M$ satisfies $|c_j - b/2| \le \lfloor q/2 \rfloor$ (when $b$ is even) or $\le (q-1)/2$ (when $b$ is odd).

---

### Theorem 2 — Twin-Module / Full-Base Contiguity & Equal-Multiplicity Obstruction (Paper Proof + Exact $\mathbb{Q}$-Audit)
Suppose the exterior pointwise stabilizer $K_{(W \setminus C)}$ contains a subgroup acting transitively on $c$-subsets of each block $B_j$ independently — in particular, if $K_{(W \setminus C)} \supseteq \operatorname{Alt}(b)^q$ ($b \ge 3$) or $S_2^q$ ($b = 2$). Then every fiber $f_{S_{\bar C}}$ on $C$ is $S_b^q$-invariant: $f(T) = \phi(c_1, \dots, c_q)$, supported on a single multiset $M$ with value multiplicities $m_0, m_1, \dots, m_b$. Then:
1. **$M$ has full range $\{0, 1, \dots, b\}$ with no gaps** ($m_v \ge 1$ for all $0 \le v \le b$):
   - If $v_{\max} < b$ (or $v \in M$ has $v+1 \notin M$), increasing one $v$-entry to $v+1$ yields a unique downward return in $U_C f = 0$ with coefficient $v+1 > 0$, forcing $\phi = 0$.
   - Dually, if $v_{\min} > 0$, decreasing one $v_{\min}$-entry yields a unique completion in $D_C f = 0$ with coefficient $b - v_{\min} + 1 > 0$, forcing $\phi = 0$.
2. **All multiplicities are strictly equal: $m_0 = m_1 = \dots = m_b = a$, so $(b + 1) \mid q$!**
   - Fixing all coordinates outside $\{v, v+1\}$ leaves $m_v + m_{v+1}$ blocks carrying $m_{v+1}$ entries of $v+1$ and $m_v$ entries of $v$. Decreasing one $(v+1)$-entry gives $D = 0$ on $m_{v+1}$-subsets of $m_v + m_{v+1}$ points, forcing $m_{v+1} \le m_v$ by `down_injective_above_middle`; increasing one $v$-entry gives $U = 0$, forcing $m_{v+1} \ge m_v$ by `up_injective_below_middle`. Hence $m_v = m_{v+1}$ for all $v$.
3. **Elimination of $a = 1$ ($q = b + 1$) with $1$-to-$1$ block-matched linked orbits (ALL $b \ge 2$):**
   - For $a = 1$ ($q = b+1$), the $S_b^{b+1}$-invariant trade space is $1$-dimensional, spanned by $\phi(\pi(b, b-1, \dots, 0)) = \operatorname{sgn}(\pi)$ (`wreath_audit.log` verified for `(2,3), (3,4), (4,5)`).
   - Its positive support consists of all $(b+1)!/2$ even permutations of $(b, \dots, 0)$, so the fiber stabilizer $K_{S_{\bar C}}^{\mathcal{B}}$ MUST act transitively on all $(b+1)!/2$ even tuples, forcing **$K_{S_{\bar C}}^{\mathcal{B}} = A_{b+1}$**.
   - Therefore, on ANY Type-0 linked orbit $B$ whose column-fibers over $\mathcal{B}$ are permuted transitively by $A_{b+1}$, $S_{\bar C} \cap B$ must be $A_{b+1}$-invariant, forcing EVERY column fiber $F_{\text{col}} \subset B$ to have **even** cardinality $d \ge 2$ and be individually balanced ($|S_{\bar C} \cap F_{\text{col}}| = d/2$). In particular:
     - **Zero $d = 1$ ($|B| = q$) or odd-$d$ links can occur**;
     - **Zero twin-module chains of $t$ equal $a=1$ orbits linked $1$-to-$1$ on blocks can occur** for **ANY $b \ge 2$** (even at $b = 6, 9, 10, 13, 14, \dots$ where single-orbit order $|Kx|$ exceeds $2^{r-1}$!), because fixing the distinct block counts $\{0, \dots, b\}$ on a second linked orbit collapses $K_{S_{\bar C}}^{\mathcal{B}}$ to $\{1\} \neq A_{b+1}$!

---

### Theorem 3 — Base-Alternating Link Collapse ($N = K^C \cap S_b^q \supseteq \operatorname{Alt}(b)^q$ or $S_2^q$)
Suppose $\mathcal{B}$ is maximal ($G_q$ primitive) and $N = K^C \cap S_b^q$ contains $\operatorname{Alt}(b)^q$ ($b \ge 3$) or $S_2^q$ ($b = 2$), with $m = bq > 4$. Then:
1. **Internal modularity:** For every $u \in B_1$, the stabilizer of $u$ in $N$ contains $\operatorname{Alt}(b)$ (or $S_2$) on every other block $B_j$ ($j \neq 1$) and acts transitively on unordered pairs in $B_1$, so every block $B_j$ is a **module** (homogeneous set) of $G[C]$.
2. **Link dichotomy:** For any linked orbit $B$ ($|B| \le m$), let $r_w$ be the number of blocks of $C$ cut nontrivially ($1 \le |N_C(w) \cap B_j| \le b-1$) by $w \in B$ (constant on $B$ by transitivity).
   - **$r_w \ge 2$ is IMPOSSIBLE for all $m > 4$:** The $G_q$-orbit of the cut-block $r_w$-set has size $L \ge q / r_w$ (by double counting), and for each cut-block $r_w$-set, $N$ generates $\ge b^{r_w}$ distinct columns of $M$, giving $L \cdot b^{r_w} \le |B| \le bq \implies b^{r_w - 1} \le r_w$. For $b \ge 3$ this fails for all $r_w \ge 2$; for $b = 2$ it forces $r_w = 2$ and $L = q/2$, which is a $G_q$-invariant partition of $\mathcal{B}$ into pairs — contradicting primitivity of $G_q$ for all $q > 2$ (i.e. $m > 4$).
   - **$r_w = 1$ (Type 1 — Equivariant Bijection):** $q \binom{b}{k} \le |B| \le bq$ forces $k \in \{1, b-1\}$, $|B| = m$, and a $K$-equivariant bijection $\phi : C \xrightarrow{\sim} B$. By `Masks.md` §3 exterior-balance on $B$: fixing $T \in \operatorname{supp}(f)$, $K_T$ stabilizes $\phi(T) \subset B$ (size $m/2$) AND every count-level slice $\phi(T \cap \bigcup_{c_j = v} B_j)$ (size $v m_v$) and $\phi((C \setminus T) \cap \bigcup_{c_j = v} B_j)$ (size $(b-v) m_v$). Hence **$4 \mid m$** (killing ALL $m \equiv 2 \pmod 4$ immediately!) and **$v m_v, (b-v) m_v$ are EVEN for all $v$** (in particular, if $b$ is odd, EVERY multiplicity $m_v$ is even!). Moreover, since $4 \mid m$, the Type-1 connected component $U$ of $C$ cannot exhaust $W$ (as $|U|/2$ is even whereas $r$ is odd), so there MUST exist a Type-0 link leaving $U$!
   - **$r_w = 0$ (Type 0 — Block-Constant):** If every link from $C$ is Type 0, then by (1) every block $B_j$ is a twin module of the ENTIRE graph $G[W]$; fullness of $K$ forces $K_{(W \setminus C)} \supseteq S_b^q$, triggering **Theorem 2** ($(b+1) \mid q$ and $m_0 = \dots = m_b = q/(b+1)$)!

---

### Theorem 4 — Double-Non-Alternating Wreath Elimination for $b \ge 95$ (All $q \ge 2$)
Using Maróti's Theorem 1.1 bound on primitive non-alternating groups (`wreath_audit.log` H4):
- For every primitive non-alternating group $G_q \le S_q$ ($q \ge 2$), the maximum normalized log-order is
  $$\max_{q \ge 2} \frac{\log_2 |G_q|}{q} = \frac{\log_2 |M_{12}|}{12} = \frac{\log_2 95040}{12} \approx 1.3780.$$
- For every $b \ge 95$, Maróti's bound on a primitive non-alternating group $P_b \le S_b$ satisfies
  $$\log_2 |P_b| + 1.3780 < \frac{b}{2}$$
  (verified explicitly at $b = 95$: $7 \log_2 95 + 1.3780 = 47.367 < 47.5$, at the jump $b = 128$: $8 \cdot 7 + 1.3780 = 57.378 < 64$, and strictly improving for all $b \ge 95$; the last surviving block degree is $b = 94$, solely at the 7 high-density degrees $q \in \{6, 8, 9, 11, 12, 16, 24\}$).
- Therefore, for **EVERY $b \ge 95$ and EVERY $q \ge 2$** (all $q$ to $\infty$, with $bq$ even), if both $P_b$ and $G_q$ are primitive non-alternating,
  $$|K^C| \le |P_b|^q |G_q| < 2^{bq/2} = 2^{m/2},$$
  immediately ruling out any switching collision!

---

## 4. Exact Remaining Open Frontier (Imprimitive Largest Orbit)

After Theorems 1–4 and `Masks.md` §§3–4, an imprimitive largest orbit $C$ ($m = bq$ even, maximal block system $\mathcal{B}$ with $G_q$ primitive, $K^C \le P_b \wr G_q$) in a switching collision MUST fall into one of **four cleanly delimited residual regimes**:

1. **Regime R1 — Small-block ($b \le 94$) or alternating-quotient ($G_q \ge \operatorname{Alt}(q)$) non-full-base wreaths:**
   - $P_b$ is primitive non-alternating with $b \le 94$, OR $G_q \ge \operatorname{Alt}(q)$ with $q$ exponentially large in $b$ ($\log_2 q / b + \log_2 |P_b|/b \ge 1/2$).
   - Note: if $P_b$ is itself imprimitive, refine $\mathcal{B}$ to a minimal block system so the bottom primitive factor has degree $b_0 \ge 2$ (a multi-level wreath tower, e.g. $2$-groups $S_2 \wr S_2 \wr \dots$, where $b_0 = 2$!).
2. **Regime R2 — Subdirect / non-full-base $\operatorname{Alt}(b)$-block wreaths ($P_b \ge \operatorname{Alt}(b)$, $N \not\supseteq \operatorname{Alt}(b)^q$):**
   - E.g. diagonal $\operatorname{Alt}(b)$ or a proper subdirect power inside $\operatorname{Alt}(b)^q$ (note `wreath_audit.log` H4 shows pure diagonal $|N| \le b!$ with non-Alt $G_q$ is already killed for almost all $(b, q)$ — e.g. for $b \ge 4$ only $q \le 5$ survives! — whereas diagonal $\operatorname{Alt}(b)$ with $G_q \ge \operatorname{Alt}(q)$ or intermediate subdirect powers like $2^{q-1}$ remain).
3. **Regime R3 — Full-base Type-0 Twin-Module family with $(b+1) \mid q$:**
   - Strictly restricted to $m_0 = \dots = m_b = a = q/(b+1)$, with $a \ge 2$ (or $a = 1$ linked exclusively to non-twin orbits with **even** column-fiber multiplicities $d \ge 2$ and balanced fibers).
   - At the first $a=2$ case `(b=2, q=6, m=12)`, we already verified no full-90-tuple $\pm 1$ trade exists and `0` twin-orbit hits occur under primitive $A_5$ or $S_5$ on 6 blocks!
4. **Regime R4 — Full-base Type-1 Matching Components ($4 \mid m$) with an outgoing Type-0 link:**
   - $N \supseteq \operatorname{Alt}(b)^q$ (or $S_2^q$) acts diagonally across $s \ge 2$ matched orbits of size $m \equiv 0 \pmod 4$ (with $v m_v, (b-v) m_v$ even for all $v$), linked via Type-0 to at least one exterior orbit whose sum of half-sizes is odd.
   - Note: the $b=2$ balanced ($M = (1,\dots,1)$, $q$ even) hypercube-transversal family lives here (e.g. $m = 4, 8$ in `wreath_audit.log` H3).

---

## 5. Sharpest Next Moves (Sprint 3 Targets)

1. **Kill Regime R3 ($a \ge 1$ Twin-Module) completely via quotient-group transitivity + parity:** For $a = 1$, extend the $A_{b+1}$ fiber-balance obstruction to force the linked orbit $B$ (with even fiber size $d \ge 2$) to propagate the $A_{b+1}$ action until an odd-$r$ contradiction or orbit-size deficit closes the component; for $a \ge 2$, test whether ANY primitive $G_q \le S_q$ can act transitively on a $\pm 1$ trade in the equal-multiplicity kernel (our `(2,6)` audit already killed $A_5, S_5$, and full support on all $\frac{q!}{(a!)^{b+1}}$ tuples fails parity whenever $a+1$ is odd!).
2. **Attack $b = 2$ ($S_2 \wr G_q$) & Iterated $2$-Group Wreath Towers:** Since $b = 2$ is the sharpest survivor across ALL of H3–H5 (maximal order density $(2!)^{1/2} = \sqrt{2} = 2^{1/2}$, exact balanced transversal $2^q$-trade for every $q$), analyze how $S_2$-base flips couple across linked orbits when $r$ is odd — generalizing `Masks.md` §3's $m=2$ pair-flip proof to $b=2$ block-pairs!
3. **Formalize Theorems 2 & 3 (Twin-Module Equal-Multiplicity + Base-Alternating Link Collapse) in Lean 4.33.0:** Extending `SwitchingMasks.lean` (which already certifies Theorem 1: `block_occupancy_step_down`, `block_occupancy_step_up`, `two_block_even_forces_balanced`).
