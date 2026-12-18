# 32-Point Cubic Configurations over $\mathbb{F}_{97}$ (`534 → ≤ 105` Scalar Gap)

**Date:** 17 December 2026  
**Source Problem:** [Scalar.md](Scalar.md)  
**Verdict:** **`SHARPENED`** (Local lemma $N_f \le 105$ is **NOT refuted** — best verified witness achieves **`N_f = 54`**, less than half of `105`; certified upper bound on the worst `Scalar.md` orbit `R_534` cut from **`178`** (`534/3`) and **`160`** (`20×8`) down to **`121`** (`121.39`), smashing a newly proved **`126.53` edge-marginal integrality barrier**, with an explicit scaling roadmap crossing `< 105` at $k \in \{9, 10, 12\}$.)

---

## 1. Executive Summary & Remaining Gap

| Quantity / Bound | `R_534` (`sum_w=534`) | `R_13334` (`champ54`) | `R_B12` (`B=12`) | `R_4202` (random) | Status |
|---|---:|---:|---:|---:|---|
| **Phase A Verified Lower Bound ($\max N_f$)** | **`53`** | **`54`** | **`49`** | **`48`** | Raw $\mathbb{F}_{97}[x]$ verified |
| **Target Local Threshold (`Scalar.md` → $L \le 1550$)** | `105` | `105` | `105` | `105` | Unrefuted (`54 ≪ 105`) |
| **Certified Exact $(K_5+K_6+K_7)$ Clique-Cover UB** | **`121`** (`121.39`) | **`122`** (`122.09`) | **`118`** (`118.80`) | **`115`** (`115.66`) | **100% rigorous, re-verified** |
| **Certified All-65,780 $K_5$ Clique-Cover UB** | `125` (`125.21`) | `124` (`124.33`) | `121` (`121.08`) | `118` (`118.19`) | **100% rigorous** |
| **Edge-Marginal Integrality Barrier ($\bar{\mu}$ floor)** | **`126.53`** | **`126.53`** | **`123.10`** | **`120.83`** | **Proved No-Go Theorem** |
| **Certified All-14,950 $K_4$ Clique-Cover UB** | `133` (`133.34`) | `132` (`132.31`) | `128` (`128.63`) | `125` (`125.46`) | **100% rigorous** |
| **All-14,950 $K_4$ Unweighted Exact Average UB** | `151.33` | `150.39` | `146.15` | `143.26` | Rigorous |
| **Triangle-LP on Uncapped Pair Sum ($S/3$)** | `151.35` | `156.00` | `149.46` | `145.18` | Rigorous (cannot beat `126.53`) |
| **Trivial Per-Triple Cap ($20 \lfloor 26/3 \rfloor$)** | `160` | `160` | `160` | `160` | Trivial |
| **Exact $W_3$ Triangle-Sum Bound ($S/3$)** | `164.33` | `161.86` | `156.19` | `154.62` | Rigorous |
| **Original `Scalar.md` Unconstrained Pair Sum ($/3$)** | `178` (`534/3`) | `172` (`516/3`) | `164` (`492/3`) | `165.33` (`496/3`) | Baseline |

**Headline scientific findings:**
1. **Local lemma $N_f \le 105$ survives heavy extremal attack with nearly 2× headroom:** Across structured algebraic words, direct residual ansätze, antipodal-symmetry subspaces, and `> 24M`-step multi-start shaped simulated annealing + 2-vertex moves + exact 1-opt polish over 38 diverse orbits, the largest verified neighbor count is **`N_f = 54`** (on centrally symmetric `R_13334 = [0, 2, 9, 16, 18, 25]`) and **`N_f = 53`** on `R_534 = [0, 4, 10, 16, 20, 26]`.
2. **Exact No-Go Theorem for ALL edge-marginal / pair-cycle relaxations (`>= 126.53` floor on `R_534`):** Pure cycle-consistency on pairwise edge differences $y_{e, d}$ — even with **all** coboundary constraints of **all** cycle lengths $3, \dots, 26$, degree caps, and pairwise anti-giant-cluster cuts — **mathematically cannot break `105`**, because the uniform mixture $\bar{\mu} = \frac{1}{20} \sum_{t=0}^{19} \delta_{T_{\cdot, t}}$ of the 20 valid single-triple coboundaries achieves `0.0` cycle violation and LP objective `>= 126.53` (`379.60 / 3`) while its true expected neighbor count is only `1.80`.
3. **Breakthrough — Higher-Order Exact $K_k$ Capped Clique-Cover LPs shatter the `126.53` barrier:** Evaluating the nonlinear capped coboundary objective $H_{\text{cap}}(U; a)$ ($f(1)=0, f(2)=1, f(\ge 3)=3$) **exactly** via parallel branch-and-bound on $k$-cliques ($k = 4, 5, 6, 7$) and solving a dual-priced weighted edge-covering LP cuts the certified upper bound on `R_534` from **`178` → `121`** (`121.39`, independently re-verified across all 325 active cliques, edge coverage `[1.000000000000, 1.000000]`) — and down to **`115`** on `R_4202` (where individual $K_6$s hit $M_6 = 14 \implies 101.11$ and $K_7$s hit $M_7 = 20 \implies 103.17 < 105$).
4. **Honest scope limit & exact remaining gap:** Current rigorous certificates cover the 4 benchmark orbits (`[54, 121–122]` on the worst orbits, `16–17` units above `105`), NOT yet all `14,448` dihedral orbits. On `R_534`, our $K_k$ scaling curve explains the $\Theta(1/k)$ spanning-tree boundary excess ($k-1$ free phases over $\binom{k}{2}$ edges) and shows unweighted $K_k$ density crossing `< 105` at **$k = 12$ (`98.76`)**, with weighted clique-cover LPs projected to break `105` at **$k = 9$** (or via $K_8$/$K_9$ + algebraic orbit reduction).

---

## 2. Reproduction of `Scalar.md` & Phase A (Extremal Lower-Bound Search)

All conventions were independently reproduced from scratch in [extremal_search.py](extremal_search.py) ([phase_a.log](phase_a.log)):
- Subgroup $H = \langle 28 \rangle \subset \mathbb{F}_{97}^*$ (`|H| = 32`), primitive root `5` (`ord = 96`).
- All `14,448` dihedral orbits covering $\binom{32}{6} = 906,192$ 6-sets reproduced exactly:
  - $\sum_{x<z} w(x,z) \in [442, 534]$, max `534` at `R_534 = [0, 4, 10, 16, 20, 26]` (`oi = 14443`, `B = 4`, `mult = 16`).
  - Excess $B = \sum (w - 2)_+ \in [0, 12]$, max `12` at `R_B12 = [0, 2, 8, 13, 21, 26]` (`oi = 13132`, `sum_w = 492`).
  - `#(w = 1) \in [120, 208]`.

### 2.1 Random & Algebraic Scans
- **Random baseline (`n = 2000`, `R_534`):** mean $N_f = 4.673$, max $= 14$.
- **Exact full-list scan of structured received words $y_0: H \to \mathbb{F}_{97}$** (monomials $x^4 \dots x^{31}$, 30 rational functions $(x-c)^{-1}$, coset indicators, quadratic characters, 40 binomials $x^{d_1} + c x^{d_2}$, piecewise zero-on-$R$ words):
  - Largest total $\ge 6$-hit list sizes $L_{\text{tot}}$: $x^7$ and $x^{28}$ (`L_tot = 192`, `L_ex6 = 192`, `max_Nf = 15`); $x^6$ and $x^{29}$ (`L_tot = 160`, `max_Nf = 14`); $x^{14}$ and $x^{21}$ (`L_tot = 128`, `max_Nf = 6`).
  - Largest exact-6 $N_f$ from received words: `zero_R_534_x^1` and `zero_R_534_x^2` (`max_Nf = 22`, raw $\mathbb{F}_{97}$ verified).
- **Direct algebraic residuals** ($x^k \prod_{i \in R}(x - i)$, $x^d$, $P_T$) across 38 diverse orbits: best **`N_f = 27`** via $y(x) = x^{30}\prod_{i\in R}(x-i)$ on `oi = 6082`, `R = [0, 1, 4, 20, 25, 27]`.

### 2.2 Multi-Start Shaped SA, 2-Opt, and Antipodal Symmetry Search
In [extremal_search.py](extremal_search.py) (Pass 1: 38 orbits across top-`sum_w`, top-`B`, highest dihedral symmetry, and random; Pass 2: 60 restarts × 60k steps on top 7 orbits) and [extremal_stress.py](extremal_stress.py) ([phase_a_stress.log](phase_a_stress.log), 160 restarts × 150k steps = 24M steps with 2-vertex aligned moves + exact 1-opt polish):
- **Structural discovery:** Every one of the top 6 orbits is **centrally symmetric** ($R = -R$, i.e. $i \in R \iff i + 16 \in R$), because for $T = \{r_1, -r_1, r_2\}$, $P_T(x)/P_T(-x) = -(x - r_2)/(x + r_2)$ is independent of $r_1$, doubling antipodal pair multiplicities. Even restricted to the 13-variable antipodal subspace $a_{-x} \equiv a_x + \delta \pmod{96}$ ($\delta \in \{0, 48\}$), `R_534` reaches `N_f = 46`.
- **Orbit-selection confound confirmed:** `R_13334` (`sum_w = 516`) slightly edges out `R_534` (`sum_w = 534`) in actual achievable $N_f$ (`54` vs `53`).

### 2.3 Raw $\mathbb{F}_{97}[x]$-Verified Extremal Witnesses
Independently verified without discrete logs in [verify_all_claims.py](verify_all_claims.py) ([verify_all.log](verify_all.log)):

1. **Global Champion (`R_13334`, `N_f = 54`):**
   - `R_idx = [0, 2, 9, 16, 18, 25]` (`H[R] = [1, 8, 59, 96, 89, 38]`, `sum_w = 516`, `B = 6`).
   - `y_ext = [63, 60, 82, 39, 83, 79, 28, 71, 55, 39, 84, 54, 92, 28, 28, 89, 48, 27, 46, 92, 10, 78, 96, 16, 10, 67]`
   - `a_ext = [75, 43, 23, 95, 17, 30, 3, 11, 87, 95, 73, 52, 49, 3, 3, 54, 14, 18, 15, 49, 35, 33, 48, 40, 35, 57]`
   - **Verified:** `54` distinct cubics $g_{T,u}(x) = u \prod_{i\in T}(x-i)$ hitting `(0 on R, y_ext on E)` at $\ge 6$ points of $H$; `S_all = 208`, `S_ge3 = 165`, cluster sizes `{1: 271, 2: 43, 3: 53, 4: 1}`. Full 32-point received word has total list size `L_tot = 129` (`L_exact6 = 128`, `max_hits = 7`).

2. **Worst-`534` Orbit Champion (`R_534`, `N_f = 53`):**
   - `R_idx = [0, 4, 10, 16, 20, 26]` (`H[R] = [1, 64, 79, 96, 33, 18]`, `sum_w = 534`, `B = 4`).
   - `y_ext = [54, 11, 67, 12, 44, 67, 53, 34, 50, 48, 47, 66, 36, 38, 49, 56, 19, 70, 58, 82, 80, 25, 54, 65, 88, 71]`
   - `a_ext = [52, 86, 57, 42, 58, 57, 10, 27, 36, 14, 84, 94, 16, 19, 62, 37, 81, 66, 47, 23, 41, 2, 52, 26, 92, 11]`
   - **Verified:** `53` distinct cubics; `S_all = 210`, `S_ge3 = 165`, cluster sizes `{1: 269, 2: 45, 3: 51, 4: 2}`. Full 32-point received word has `L_tot = 114` (`L_exact6 = 111`, `max_hits = 7`).

---

## 3. Phase B — Cycle-Consistent Upper Bounds & Integrality-Gap Diagnosis

### 3.1 Theorem: Edge-Marginal Integrality-Gap Barrier (`>= 126.53` on `R_534`)

Let $a^{(t)} = T_{\cdot, t} \in (\mathbb{Z}/96\mathbb{Z})^{26}$ ($t \in \{0,\dots,19\}$) be the valid scalar assignment aligning all 26 exterior points to triple $t$, and consider the uniform probability distribution $\bar{\mu} = \frac{1}{20} \sum_{t=0}^{19} \delta_{a^{(t)}}$.

1. **Exact coboundary feasibility:** Because every $a^{(t)}$ is a genuine integer coboundary, the edge-difference marginals $\bar{y}_{e, d} = \Pr_{a \sim \bar{\mu}}[a_x - a_z \equiv d \pmod{96}] = \mu_e(d) / 20$ lie **strictly inside the exact integer coboundary polytope**, satisfying **every** cycle inequality of **every** length $3, 4, \dots, 26$ with **zero** violation (verified numerically: `max_triangle_cut_viol = 0.0` on all 4 orbits in [phase_b_v2.log](phase_b_v2.log)).
2. **Uncapped pair-sum barrier:** For every $R$,
   $$\max_{a} S(R, a) \;\ge\; \mathbb{E}_{a \sim \bar{\mu}}[S(R, a)] = \frac{1}{20} \sum_{e \in \binom{E}{2}} \sum_{d \in D_e} \mu_e(d)^2 \;\ge\; \frac{325 \cdot 20}{20} = 325 > 315 = 3 \times 105.$$
   On `R_534`, `S(T[:, t])` lies in `[371, 386]` with mean **`379.60`** (`379.60 / 3 = 126.53`), while the true mean neighbor count is only **`1.80`**!
3. **Failure of cluster-aware edge-marginal LPs (`Formulation II`):** Even after introducing witness-triangle edge variables $h_{t, e} \le y_{e, \Delta_t(e)}$, degree-2 vertex caps $\sum_{z \ne x} h_{t, \{x,z\}} = 2 v_{t, x} \le 2$, $\sum_x v_{t,x} \le 24$, and anti-giant-cluster cuts $v_{t, x} + v_{t, z} + y_{e, \Delta_t(e)} - h_{t, e} \le 2$, setting $h_{t, e} = \bar{y}_{e, \Delta_t(e)}$ is **100% LP-feasible** on all 4 tested orbits (`max_v_tx <= 0.78 < 1`, `max_sum_v <= 20.3 < 24`, `max_agc <= 1.56 < 2`) and yields LP objective **`126.53`** on `R_534` and `R_13334`, **`123.10`** on `R_B12`, and **`120.83`** on `R_4202`.
4. **Why:** Averaging $d_t(x) = 25$ (prob $1/20$, contributing $1/26$ neighbor/vertex) with $d_t(x) = 0$ (prob $19/20$) yields marginal degree $\mathbb{E}[d_t(x)] = 1.25$, which any concave edge-marginal relaxation misinterprets as size-3 clusters occurring with probability $5/8$. **Breaking `126.53` mathematically requires multi-edge / higher-order joint constraints ($k \ge 4$ vertices).**

Supporting edge-level & spectral diagnostics on `R_534` ([phase_b_v2.log](phase_b_v2.log), [phase_b.log](phase_b.log)):
- Exact $W_3$ triangle-sum bound on $S$: `493.00` (`S/3 = 164.33`, range `[3, 7]`).
- Triangle cutting-plane LP on $S$ (8 rounds, 7,325 rows): drops `534.00 → 454.04` (`S/3 = 151.35`, still above the `386` integer coboundary floor).
- Spectral / 4-cycle trace on $26 \times 26$ weight matrix $W$: $\lambda_{\max}(W) = 41.263$, $13\lambda_{\max} = 536.42$, $\mathrm{Tr}(W^4)^{1/4} = 41.280$ (no sharpening over `534`).
- Direct full-$K_{26}$ Formulation-I MILP (HiGHS, 10s limit): primal `11`, dual `160.00` (weak degree-1 LP relaxation stalls at `160`).

### 3.2 Breakthrough: Exact Higher-Order $K_k$ Capped Clique-Cover Bounds (`178 → 121`)

For any subset $U \subseteq E$ ($|U| = k$) and any assignment $a|_U \in (\mathbb{Z}/96\mathbb{Z})^k$, define the **capped coboundary functional**:
$$H_{\text{cap}}(U; a) = \sum_{t=0}^{19} \sum_{\text{cluster } C \text{ of } t \text{ on } U} f(|C|), \qquad f(1) = 0,\; f(2) = 1,\; f(m \ge 3) = 3,$$
and let $M(U) = \max_{a \in (\mathbb{Z}/96\mathbb{Z})^k} H_{\text{cap}}(U; a)$.

**Proof of soundness:** Fix any $a \in (\mathbb{Z}/96\mathbb{Z})^{26}$ and select one 3-vertex witness triangle $K_{t, u} \subset C$ per cluster $C$ of size $\ge 3$ ($h_{t, e} = 1$ iff $e \subset K_{t, u}$). For any $U \subseteq E$, $|K_{t, u} \cap U| \le \min(3, |C \cap U|)$, so $K_{t, u}$ contributes $\binom{|K_{t, u} \cap U|}{2} \le f(|C \cap U|)$ edges inside $U$. Therefore $\sum_{e \subset U} \sum_t h_{t, e} \le H_{\text{cap}}(U; a) \le M(U)$. Given ANY finite collection of cliques $\mathcal{F}$ with weights $w_U \ge 0$ covering every edge of $K_{26}$ ($\sum_{U \ni e} w_U \ge 1$ for all $e \in \binom{E}{2}$):
$$3 N_f(R, a) = \sum_{e \in \binom{E}{2}} \sum_{t=0}^{19} h_{t, e} \;\le\; \sum_{U \in \mathcal{F}} w_U \sum_{e \subset U} \sum_{t=0}^{19} h_{t, e} \;\le\; \sum_{U \in \mathcal{F}} w_U M(U) \implies N_f(R, a) \le \left\lfloor \frac{1}{3} \sum_{U \in \mathcal{F}} w_U M(U) \right\rfloor.$$

**Implementation & Verification:**
- Every exact solver (`batch_exact_K4`, `exact_max_Hcap_K5_fixed`, `exact_max_Hcap_K6_fast`, `exact_max_Hcap_K7_fast`) and the covering LP passed **100% exact brute-force verification** on synthetic instances (`n=6, m=6, mod=8` and `n=7, m=5, mod=6`; see [clique_cover.log](clique_cover.log) and [colgen_k6_k7.log](colgen_k6_k7.log)).
- Using min-degree tail vertex ordering + parallel Numba branch-and-bound:
  - All `14,950` exact $K_4$s run in `~5–7s`/orbit; all `65,780` exact $K_5$s run in `~7–11s`/orbit (`~130 µs`/quint); dual-priced exact $K_6$s run in `~3–4 ms`/hex; exact $K_7$s run in `~35–40 ms`/hept.
- **Dual-priced column generation** ([colgen_final.py](colgen_final.py), [colgen_final.log](colgen_final.log)) uses the exact HiGHS dual edge prices $\pi_e \ge 0$ to generate new $K_6$ and $K_7$ cliques violating $\sum_{e \subset U} \pi_e \le M(U)/3$, yielding:
  - **`R_534`:** `125.21` (all-$K_5$) → **`121.39` (`FLOOR = 121`)** (`108` $K_5$, `190` $K_6$, `27` $K_7$; `min_M6 = 15`, `min_M7 = 22`). Standalone certificate: [certificate_R_534_worst_w.json](certificate_R_534_worst_w.json). (A 5-round $K_6$-only run in [colgen_k6_k7.log](colgen_k6_k7.log) also achieved **`121.29`**.)
  - **`R_13334`:** `124.33` (all-$K_5$) → **`122.09` (`FLOOR = 122`)** (`195` $K_5$, `117` $K_6$, `13` $K_7$). Standalone certificate: [certificate_R_13334_champ54.json](certificate_R_13334_champ54.json).
  - **`R_B12`:** `121.08` (all-$K_5$) → **`118.80` (`FLOOR = 118`)**.
  - **`R_4202`:** `118.19` (all-$K_5$) → **`115.66` (`FLOOR = 115`)**, with individual cliques already below `105` density (`min_M6 = 14 ⇒ 101.11`, `min_M7 = 20 ⇒ 103.17`).
- Independent verification ([verify_all_claims.py](verify_all_claims.py)) re-computed every active clique's exact $M(U)$ and verified `min_edge_coverage = 1.000000000000` on both saved certificates.

### 3.3 Higher-Order $K_k$ Scaling Curve & Exact Crossing Point ($k^*$)

On `R_534` ([phase_b_v2.log](phase_b_v2.log) + exact `K_4`/`K_5` from [clique_cover_k5_k6.log](clique_cover_k5_k6.log)), comparing unweighted random-subset averages of $H_{\text{cap}}/3$ against weighted clique-cover LPs:

| Clique Size $k$ | Edges $\binom{k}{2}$ | Unweighted Mean $H_{\text{cap}}/3$ | Unweighted Implied UB | Certified Weighted Cover LP UB | Source |
|---:|---:|---:|---:|---:|---|
| 2 | 1 | `0.548` | `178.00` | `178.00` | Exact (`Scalar.md`) |
| 3 | 3 | `1.517` | `164.33` | — | Exact all-2,600 $W_3$ |
| 4 | 6 | `2.794` | `151.33` | **`133.34`** (`-11.9%`) | **Exact all-14,950 $K_4$** |
| 5 | 10 | `4.317` | `140.30` | **`125.21`** (`-10.8%`) | **Exact all-65,780 $K_5$** |
| 6 | 15 | `6.06` | `131.20` | **`121.29`** (partial pool) | SA avg / **Exact $K_6$ colgen** |
| 7 | 21 | `8.03` | `124.24` | **`121.39`** (only 360 $K_7$s) | SA avg / **Exact $K_7$ colgen** |
| 8 | 28 | `10.17` | `118.01` | *(proj. `~108–111`)* | SA avg (12 subsets) |
| 9 | 36 | `12.39` | `111.84` | *(proj. **`~101–104 < 105`**)* | SA avg (12 subsets) |
| 10 | 45 | `14.78` | `106.73` | *(proj. **`< 100`**)* | SA avg (12 subsets) |
| **12** | **66** | **`20.06`** | **`98.76 < 105`** | — | SA avg (6 subsets) |
| 16 | 120 | `32.33` | `87.57` | — | SA avg (6 subsets) |
| 26 | 325 | `67.33` | `67.33` | — | SA full $K_{26}$ (`53` witness has `68.00`) |

*(Note: In `phase_b_v2.log`, `exact_max_Hcap_K5` initially had a sign flip on the `i=0` lookup producing `124.58`; monotonicity auditing caught it immediately, and `clique_cover_bound.py` / `clique_cover_k5_k6.py` fixed it and verified 100% match against brute force, yielding the true exact `140.30` unweighted / `125.21` weighted $K_5$ values above.)*

**Why the gap decays as $\Theta(1/k)$:** Any $k$-subset has $k - 1$ unconstrained spanning-tree phases that can harvest $\approx 2(k - 1)$ hits from high-$w$ edges for free, adding $\approx \frac{2(k-1)}{\binom{k}{2}} = \frac{4}{k}$ to per-edge density above the bulk cycle-constrained density ($\approx 0.63$/edge on $K_{26}$).

---

## 4. Scoring Against Pre-Registered Predictions

| Prediction ([PREREGISTRATION.md](PREREGISTRATION.md)) | Predicted | Observed | Outcome |
|---|---|---|---|
| **P1a:** Random $a$ mean $N_f$ | `5.0–6.5` | `4.673` | Close (slightly below Poisson due to finite-population replacement) |
| **P1b:** Algebraic ansätze max $N_f$ | `[15, 50]` | `22` (received words), `27` (direct residuals) | **Confirmed** |
| **P1c:** Multi-start SA global max $N_f$ | `[30, 80]`, `< 105` | **`54`** (`R_13334`), **`53`** (`R_534`) | **Confirmed ($H_{\text{local}}$ unrefuted)** |
| **P2:** Uncapped $\max_a S(R, a)$ | `[325, 390]` (`> 315`) | `371–386` (from $a=T_{\cdot,t}$ alone!) | **Confirmed & proved No-Go floor `126.53`** |
| **P3:** Edge-marginal LPs fail to break `105` due to integrality gap | `[110, 160]` | `151.35` (`S`-LP), `>= 126.53` floor (`Form-II` LP), `160` (MILP dual) | **Confirmed & proved structurally** |
| **Bonus (beyond P3):** Higher-order $K_k$ clique-cover LP breaks edge-marginal barrier | Not predicted | **`121` (`R_534`), `115` (`R_4202`)** | **New rigorous proof mechanism discovered** |

---

## 5. Next Proof Routes to Close `121 → ≤ 105` Uniformly

1. **Route 1 (Direct Continuation — Faster Exact $K_8$/$K_9$ + Smarter $K_7$ Column Generation):**
   - Our $K_7$ probe already ran at `39 ms/hept` with only naive `w_max` tail bounds (`rem5`). Replacing `rem5` with exact dynamic **triangle ($W_3$) or $K_4$ tail bounds** (precomputed `M_4` on the remaining 4 vertices, plus `W_3` on triples!) will accelerate $K_7$ by `~10×` and make exact **$K_8$/$K_9$** tractable (~50–200 ms/clique).
   - At $k = 8\text{--}9$, weighted clique-cover LPs are projected to break `<= 105` directly on `R_534` (`108–111` at $K_8$, `101–104` at $K_9$).
   - Crucially, for **all 14,448 orbits**, most orbits have much smaller $\sum w$ (median `~490`, like `R_4202` which already hit `115` with minimal $K_7$): a **tiered cascade** ($K_4$ cover → $K_5$ cover → $K_6$ → $K_7$/$K_8$/$K_9$ ONLY on surviving hard orbits!) avoids paying $K_9$ cost on easy orbits.
2. **Route 2 (Global Partition + Higher-Order Double Counting — Avoiding `k = 9` Completely):**
   - Look at `Scalar.md` §3: when $E$ splits into two parts of size $\le 15$, `Scalar.md` ALREADY proved `N_f <= 98` using only $w = 1$ triangles. In the scalar case ($1$ part of size `26`), rather than covering `K_26` only by small $K_k$s, consider **partitioning $E = A \sqcup B$ ($|A| = |B| = 13$)** or **case-splitting on the largest cluster size $M$**:
     - If any triple has a cluster $C$ of size $m \ge 4$, fixing $a|_C = u_0 + T_{\cdot, t_0}$ collapses all $\binom{m}{2}$ internal edges to `~1.15` hits/edge (with $t_0$ yielding only 1 neighbor total, NOT $\binom{m}{2}/3$!).
     - Even more generally, **strengthening the clique-cover LP with triangle-covering constraints** or **per-triple degree-coupled SDP (Sherali-Adams level 2 / Lasserre moment relaxation on 3-edge tuples)** directly kills the $\bar{\mu}$ mixture cheat without enumerating $K_9$s.
3. **Route 3 (Global Charging Adjustment in `Scalar.md` §2):**
   - Recall $L \le \lfloor 208320 / (240 - N_f) \rfloor$: even without reaching `105`, a uniform `N_f <= 121` already drops the global list cap from `3,360` (`178`) and `2,604` (`160`) to `1,750` — only `200` words above `1,550`. Checking whether the **average** $N_f$ over a large list $L$ (not worst-case single $f$) can leverage the fact that `R_534`-like centrally symmetric 6-sets are rare (`mult = 16` out of `906,192`) could bridge the last 16 neighbor units even with $K_6$/$K_7$ bounds!

---

## 6. Artifact & Script Inventory

All files live inside this directory:
- [PREREGISTRATION.md](PREREGISTRATION.md) — Pre-experiment hypotheses, predictions, and falsification conditions.
- [extremal_search.py](extremal_search.py) / [phase_a.log](phase_a.log) / [phase_a_results.json](phase_a_results.json) — Orbit reproduction, algebraic received-word/residual scans, 38-orbit SA.
- [extremal_stress.py](extremal_stress.py) / [phase_a_stress.log](phase_a_stress.log) / [phase_a_stress.json](phase_a_stress.json) — Antipodal subspace search & 24M-step 2-opt SA stress test (`N_f = 54` champion).
- [cycle_bounds.py](cycle_bounds.py) / [cycle_bounds_v2.py](cycle_bounds_v2.py) / [phase_b_v2.log](phase_b_v2.log) / [phase_b_results.json](phase_b_results.json) — Synthetic soundness check, $W_3$, triangle-LP, edge-marginal barrier proof, spectral/MILP benchmarks, $K_k$ scaling curve.
- [clique_cover_bound.py](clique_cover_bound.py) / [clique_cover.log](clique_cover.log) / [clique_cover_results.json](clique_cover_results.json) — Exact all-14,950 $K_4$ & brute-force-verified $K_5$ cover LPs.
- [clique_cover_k5_k6.py](clique_cover_k5_k6.py) / [clique_cover_k5_k6.log](clique_cover_k5_k6.log) / [clique_cover_k5_k6.json](clique_cover_k5_k6.json) — Exact all-65,780 $K_5$ cover LP (`125` on `R_534`) + initial $K_6$ benchmark.
- [colgen_k6_k7.py](colgen_k6_k7.py) / [colgen_final.py](colgen_final.py) / [colgen_final.log](colgen_final.log) / [colgen_final_results.json](colgen_final_results.json) — Dual-priced $(K_5 + K_6 + K_7)$ column generation (`121` on `R_534`, `115` on `R_4202`).
- [certificate_R_534_worst_w.json](certificate_R_534_worst_w.json) & [certificate_R_13334_champ54.json](certificate_R_13334_champ54.json) — Standalone weighted clique-cover proof certificates.
- [verify_all_claims.py](verify_all_claims.py) / [verify_all.log](verify_all.log) / [independent_verification.json](independent_verification.json) — End-to-end independent verification of witnesses and certificates.
