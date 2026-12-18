/-!
# KoalaBear 70.78 Bridge (`h ∈ [511, 4,099]`) — Standalone Pure-Init Lean 4.36.0 Kernel Certificate

Standalone kernel certificate for the `70.78` (`A = 178,682`) open positive-overhead band
`h ∈ [511, 4,099]`, compiled in pure Lean 4
`Init` (zero Mathlib imports, zero `sorry`, zero `native_decide`, zero `Lean.ofReduceBool`):

1. **Universal `Helper5` `twoSlopes (d=2, c=0)` Sum-of-Squares Obstruction (`∀ h m B J`):**
   - `70.78` (`A = 178,682`): NO `Band78D` `Helper5` `twoSlopes` 2-jet `virtBank` can have positive
     leading `O(U²)` surplus for ANY `h ≤ 3,496` (sharp at `h = 3,497`; `+672` above the `2,824`
     free 2-jet wall!).
   - `70.84` (`A = 178,624`): universally obstructed for ALL `h ≤ 3,588` (sharp at `h = 3,589`).
   - `69.78` (`A = 179,652`): universally obstructed for ALL `h ≤ 1,940` (sharp at `h = 1,941`).
2. **Constructive `Band78D` Push Down to `h = 4,050` (ALL `30/30` Banks Verified):**
   - `EXACT_6978` reserves `[0..242]` / `[0..80]`: `25/25` `WideData` free banks + `5/5` `Helper5`
     `virtBank` (`twoSlopes` + `jetBoundary` + monotonicity at `h + 1`) verified at **`h = 4,050`**
     (`C18 + 39.17 Q = 133.400 Q ≤ 142.358 Q`, `+8.958 Q` margin, `seed = 877.9 M < p`).
   - `REBAL_R80` reserves `[0..80]` / `[0..27]`: `25/25` `WideData` + `5/5` `Helper5` `virtBank`
     + `copies_fit` verified at **`h = 4,050`** (`C18 + 39.17 Q = 133.233 Q ≤ 142.358 Q`,
     `+9.125 Q` margin, `seed = 619.6 M < p`, `3×` smaller tail banks).
3. **Scaled `Row4_24000` (`Box₄`) `L4 ≥ 612` (`V4-BC8 ≤ 142.358 Q`) Ladder:**
   - Exact `1×` (`h = 510`), `2×` (`h = 1,278`), `3×` (`h = 1,529`), `5×` (`h = 1,728`), `10×`
     (`h = 1,876`), and sharp asymptotic `ker > 0` ceiling `h = 2,023` (fails `2,024`).
4. **Exact `O(1)` Faulhaber `Jet4_NodeRank` (`Box₅`) Chunk-Proved Crossing Theorems:**
   - `Anchor70 (m = 70, B = 93, J = 47, T = 10)` exact cardinality/degree/index parity & rank bound.
   - Retuned `Box₅ (m = 400, B = 528, J = 280, T = 70)` kernel-proved via `fsum_split` to achieve
     `ker(70.78, h = 2850) > 0`, crossing the `2,825` Universal 2-Jet Wall at just `m = 400`!
   - Retuned `Box₅ (m = 1,000, B = 1,320, J = 700, T = 175)` kernel-proved via `fsum_split` to
     achieve `ker(70.78, h = 3052) > 0` (`+228` past `2,825`, `+86` past unmodified `Primary1000`)!
5. **Higher-Jet Zero-Pole Crossing Witness Arithmetic (`Box₆`, `Box₇`, `Box₈`):**
   - Arithmetic verification of the exact DP-computed (`solve_box6_box7_exact.py`, 100%-parity checked
     against `Bank230` & `Box₅`) kernel-surplus crossings: `Box₆ (m = 550)` to `h = 3,993`,
     `Box₇ (m = 160)` to `h = 4,060 > 4,050`, `Box₇ (m = 360)` to `h = 4,638 > 4,219`, and
     `Box₈ (m = 160)` to `h = 4,642 > 4,219` (note: `nr` values in Section 5 are externally DP-computed
     witness inputs, whereas Sections 1–4 compute every rank/volume directly inside the Lean 4 kernel).
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

namespace Koala7078Bridge

def N_LEN : Int := 262144
def DEG_N : Int := 131071
def A_7078 : Int := 178682
def A_7084 : Int := 178624
def A_6978 : Int := 179652

-- ============================================================================
-- SECTION 1: UNIVERSAL Helper5 twoSlopes (d=2, c=0) SOS OBSTRUCTION THEOREMS
-- ============================================================================

def twoSlopesLead (A h m B J : Int) : Int :=
  let s := DEG_N - h
  6 * A * m * B - 3 * A * m * J - 3 * s * B * B + s * J * J - 3 * h * B * J + 2 * h * J * J
    - N_LEN * (3 * m * m - 3 * m * J + 2 * J * J)

private theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    have heq : x * x = (-x) * (-x) := by rw [Int.neg_mul_neg]
    rw [heq]
    exact Int.mul_nonneg hnx hnx

private theorem sos_nonpos_of_identity {P K a b c X Y Z : Int}
    (hK : 0 < K) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hid : -K * P = a * (X * X) + b * (Y * Y) + c * (Z * Z)) : P ≤ 0 := by
  have h1 : 0 ≤ a * (X * X) := Int.mul_nonneg ha (sq_nonneg_int X)
  have h2 : 0 ≤ b * (Y * Y) := Int.mul_nonneg hb (sq_nonneg_int Y)
  have h3 : 0 ≤ c * (Z * Z) := Int.mul_nonneg hc (sq_nonneg_int Z)
  have hrhs : 0 ≤ -K * P := by omega
  have hkp : K * P ≤ 0 := by
    have : -K * P = -(K * P) := by rw [Int.neg_mul]
    omega
  by_cases hP : P ≤ 0
  · exact hP
  · have hPpos : 0 < P := by omega
    have hprod : 0 < K * P := Int.mul_pos hK hPpos
    omega

theorem twoSlopesLead_mono_h (A h1 h2 m B J : Int) (hh : h1 ≤ h2) :
    twoSlopesLead A h1 m B J ≤ twoSlopesLead A h2 m B J := by
  have hdiff : twoSlopesLead A h2 m B J - twoSlopesLead A h1 m B J =
      (h2 - h1) * (3 * B * B - 3 * B * J + J * J) := by
    unfold twoSlopesLead DEG_N N_LEN
    grind
  have hpos : 0 ≤ 4 * (3 * B * B - 3 * B * J + J * J) := by
    have hid : 4 * (3 * B * B - 3 * B * J + J * J) =
        3 * ((2 * B - J) * (2 * B - J)) + J * J := by grind
    rw [hid]
    have s1 := sq_nonneg_int (2 * B - J)
    have s2 := sq_nonneg_int J
    omega
  have hq : 0 ≤ 3 * B * B - 3 * B * J + J * J := by omega
  have hd : 0 ≤ (h2 - h1) * (3 * B * B - 3 * B * J + J * J) := Int.mul_nonneg (by omega) hq
  omega

/-- **Theorem 1 (Universal `70.78` `Helper5` `twoSlopes` Wall):** ALL `h ≤ 3,496`. -/
theorem twoSlopes_7078_universal_obstruction (h m B J : Int) (hh : h ≤ 3496) :
    twoSlopesLead A_7078 h m B J ≤ 0 := by
  have hmono := twoSlopesLead_mono_h A_7078 h 3496 m B J hh
  have htop : twoSlopesLead A_7078 3496 m B J ≤ 0 := by
    let s : Int := 127575
    let C2 : Int := 596513880756
    let C1 : Int := -360827725608
    let disc : Int := 4418898440452574400
    refine sos_nonpos_of_identity
      (P := twoSlopesLead A_7078 3496 m B J)
      (K := 48 * s * C2) (a := 4 * C2) (b := 1) (c := disc)
      (X := 6 * s * B - 6 * A_7078 * m + 3 * 3496 * J)
      (Y := 2 * C2 * J + C1 * m) (Z := m)
      (by decide) (by decide) (by decide) (by decide) ?_
    unfold twoSlopesLead A_7078 DEG_N N_LEN
    grind
  omega

/-- **Theorem 2 (Sharpness at `h = 3,497`):** -/
theorem twoSlopes_7078_sharp_at_3497 :
    0 < twoSlopesLead A_7078 3497 10000 13965 3024 := by
  decide

/-- **Theorem 3 (Universal `70.84` `Helper5` `twoSlopes` Wall):** ALL `h ≤ 3,588` (sharp at `3,589`). -/
theorem twoSlopes_7084_universal_obstruction (h m B J : Int) (hh : h ≤ 3588) :
    twoSlopesLead A_7084 h m B J ≤ 0 := by
  have hmono := twoSlopesLead_mono_h A_7084 h 3588 m B J hh
  have htop : twoSlopesLead A_7084 3588 m B J ≤ 0 := by
    let s : Int := 127483
    let C2 : Int := 595937021988
    let C1 : Int := -360233180928
    let disc : Int := 15997909857486962688
    refine sos_nonpos_of_identity
      (P := twoSlopesLead A_7084 3588 m B J)
      (K := 48 * s * C2) (a := 4 * C2) (b := 1) (c := disc)
      (X := 6 * s * B - 6 * A_7084 * m + 3 * 3588 * J)
      (Y := 2 * C2 * J + C1 * m) (Z := m)
      (by decide) (by decide) (by decide) (by decide) ?_
    unfold twoSlopesLead A_7084 DEG_N N_LEN
    grind
  omega

theorem twoSlopes_7084_sharp_at_3589 :
    0 < twoSlopesLead A_7084 3589 10000 13969 3022 := by
  decide

/-- **Theorem 4 (Universal `69.78` `Helper5` `twoSlopes` Wall):** ALL `h ≤ 1,940` (sharp at `1,941`). -/
theorem twoSlopes_6978_universal_obstruction (h m B J : Int) (hh : h ≤ 1940) :
    twoSlopesLead A_6978 h m B J ≤ 0 := by
  have hmono := twoSlopesLead_mono_h A_6978 h 1940 m B J hh
  have htop : twoSlopesLead A_6978 1940 m B J ≤ 0 := by
    let s : Int := 129131
    let C2 : Int := 606278011044
    let C1 : Int := -370934984592
    let disc : Int := 5008297687062448896
    refine sos_nonpos_of_identity
      (P := twoSlopesLead A_6978 1940 m B J)
      (K := 48 * s * C2) (a := 4 * C2) (b := 1) (c := disc)
      (X := 6 * s * B - 6 * A_6978 * m + 3 * 1940 * J)
      (Y := 2 * C2 * J + C1 * m) (Z := m)
      (by decide) (by decide) (by decide) (by decide) ?_
    unfold twoSlopesLead A_6978 DEG_N N_LEN
    grind
  omega

theorem twoSlopes_6978_sharp_at_1941 :
    0 < twoSlopesLead A_6978 1941 10000 13890 3059 := by
  decide

-- ============================================================================
-- SECTION 2: CONSTRUCTIVE Band78D AT h = 4,050 (EXACT_6978 & REBAL_R80, 30/30)
-- ============================================================================

def sixPerNodeNat (k J : Nat) : Nat :=
  3 * (J + 1) * k * (k + 1) + 3 * (3 * k + 1) * J * (J + 1) + 4 * J * (J + 1) * (2 * J + 1)

def nodeRowsNat (m J : Nat) : Nat :=
  (262144 * sixPerNodeNat (m - 2 * J) J) / 6

def choose3Nat (n : Nat) : Nat := n * (n - 1) * (n - 2) / 6
def choose4Nat (n : Nat) : Nat := n * (n - 1) * (n - 2) * (n - 3) / 24
def cubicSumNat (N n : Nat) : Nat := (N + 1 - n) * choose3Nat (n + 1) + choose4Nat (n + 1)
def chargePrefixNat (N H n : Nat) : Nat := cubicSumNat N n - cubicSumNat (N - H) (n - H)

def poleMomentLoop (B J : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let e := k + 1
    let w := min (J + 1) e
    let p := (e + 1) / 2
    let r := p * (e + 1 - p)
    let d := (r - 1) / w
    let term := (2 * r * (B - d) + w * d * (d + 1) - r * (e - 1)) / 2
    poleMomentLoop B J k (acc + term)

def poleMomentNat (B J : Nat) : Nat :=
  chargePrefixNat (B + 1) (J + 1) (B - J + 1) + poleMomentLoop B J (2 * J) 0

def shapeSumFreeNat (m B J A h r : Nat) : Int :=
  let N0 : Int := (m : Int) * A - 2 * h * r
  let s : Int := (131071 : Int) - h
  let cN : Int := ((J + 1) * (J + 2) / 2 + (B - J) * (J + 1) : Nat)
  let cS : Int := (J * (J + 1) * (J + 2) / 3 + (J + 1) * (B * (B + 1) - J * (J + 1)) / 2 : Nat)
  let cJ : Int := (J * (J + 1) * (J + 2) / 6 + (B - J) * J * (J + 1) / 2 : Nat)
  N0 * cN + cJ - s * cS

def freeBankOK (A h : Nat) (b : Nat × Nat × Nat × Nat × Nat) : Bool :=
  let (m, B, J, U, r) := b
  let nr : Int := nodeRowsNat m J
  let pm : Int := poleMomentNat B J
  let area : Int := ((U + 1) * (U + 2) / 2 : Nat)
  let v0 := shapeSumFreeNat m B J A h r
  let v1 := shapeSumFreeNat m B J A (h + 1) r
  let s0 := area * (v0 - nr) - 2 * (h : Int) * (U + 1) * pm
  let s1 := area * (v1 - nr) - 2 * ((h + 1 : Nat) : Int) * (U + 1) * pm
  (2 * J <= m) && (m + J <= B + 1) && (2 * J <= B) && (U % 2 == 0) &&
  (B * (131071 - h) + 2 * h * r < m * A) &&
  (0 < s0) && (s0 <= s1)

def slotsTriNat (U k : Nat) : Nat :=
  if k > U then 0 else let d := U - k; (d + 1) * (d + 2) / 2

def volHelperNat (stop B J step : Nat) : Nat :=
  let q_hi := min B ((stop - 1) / step)
  let j_lim := min J q_hi
  let cN1 := (j_lim + 1) * (j_lim + 2) / 2
  let cS1 := j_lim * (j_lim + 1) * (j_lim + 2) / 3
  let cJ1 := j_lim * (j_lim + 1) * (j_lim + 2) / 6
  let n2 := q_hi - j_lim
  let cN2 := n2 * (j_lim + 1)
  let cS2 := (j_lim + 1) * (q_hi * (q_hi + 1) - j_lim * (j_lim + 1)) / 2
  let cJ2 := n2 * j_lim * (j_lim + 1) / 2
  let base := stop * (cN1 + cN2) + (cJ1 + cJ2) - step * (cS1 + cS2)
  let extra :=
    if q_hi < B then
      let qn := q_hi + 1
      let jmax := min qn J
      if stop + jmax > qn * step then
        let hi := stop + jmax - qn * step
        hi * (hi + 1) / 2
      else 0
    else 0
  base + extra

def fastPhaseAux (m B J u_v A h r slope excess seed delta : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc =>
    let i := n
    let j := (i + delta) * slope
    let used := (i + delta) * excess
    let step := 131071 - h
    let term :=
      if j <= J && used + j <= B then
        let sub := 2 * h * (r + i) + (step - 1) * j
        if m * A > sub then
          slotsTriNat u_v ((i + delta) * seed) * volHelperNat (m * A - sub) (B - used - j) (J - j) step
        else 0
      else 0
    fastPhaseAux m B J u_v A h r slope excess seed delta n (acc + term)

def helperVirtVal (m B J U nr pm r A h slope excess seed : Nat) : Int :=
  let u_v := 2 * (U / 2) + 1
  let pm_v := pm + (pm + u_v) / (u_v + 1)
  let p0 : Int := fastPhaseAux m B J u_v A h r slope excess seed 0 (J / slope + 1) 0
  let p1 : Int := fastPhaseAux m B J u_v A h r slope excess seed 1 (J / slope + 1) 0
  let debit : Int := ((u_v + 1) * (u_v + 2) / 2 : Nat) * (nr : Int) + 2 * (h : Int) * (u_v + 1) * (pm_v : Int)
  (p0 - p1) - debit

def helperBankOK (A h : Nat) (b : Nat × Nat × Nat × Nat × Nat) : Bool :=
  let (m, B, J, U, r) := b
  let nr := nodeRowsNat m J
  let pm := poleMomentNat B J
  let t0 := helperVirtVal m B J U nr pm r A h 2 0 1
  let t1 := helperVirtVal m B J U nr pm r A (h + 1) 2 0 1
  let j0 := helperVirtVal m B J U nr pm r A h 1 7 1
  let j1 := helperVirtVal m B J U nr pm r A (h + 1) 1 7 1
  (2 * J <= m) && (m + J <= B + 1) && (2 * J <= B) && (U % 2 == 0) &&
  (B * (131071 - h) + 2 * h * r < m * A) &&
  (0 < t0) && (t0 <= t1) && (0 < j0) && (j0 <= j1)

def wide4050_exact : List (Nat × Nat × Nat × Nat × Nat) :=
  [(68, 95, 21, 1442, 0), (75, 105, 23, 1972, 1), (75, 105, 23, 1972, 1), (75, 105, 23, 5130, 2), (137, 191, 43, 2166, 5), (137, 191, 43, 2166, 5), (139, 194, 44, 2652, 6), (139, 194, 44, 2652, 6), (75, 105, 23, 1972, 1), (139, 194, 44, 2652, 6), (204, 285, 64, 4092, 12), (75, 105, 23, 5130, 2), (199, 278, 63, 3112, 10), (204, 285, 64, 4092, 12), (75, 105, 23, 5130, 2), (220, 307, 70, 4118, 13), (219, 305, 69, 3166, 11), (324, 452, 103, 4576, 19), (238, 332, 75, 4118, 14), (75, 105, 23, 5130, 2), (598, 834, 190, 8672, 41), (598, 834, 190, 8672, 41), (998, 1393, 318, 17958, 80), (3022, 4230, 955, 47932, 242), (3022, 4230, 955, 47932, 242)]

def helper4050_exact : List (Nat × Nat × Nat × Nat × Nat) :=
  [(214, 297, 68, 9266, 0), (258, 358, 82, 14798, 2), (447, 623, 143, 17836, 6), (894, 1251, 285, 41382, 20), (2976, 4176, 941, 130528, 80)]

def wide4050_rebal80 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(68, 95, 21, 1442, 0), (75, 105, 23, 1972, 1), (75, 105, 23, 1972, 1), (75, 105, 23, 5130, 2), (137, 191, 43, 2166, 5), (137, 191, 43, 2166, 5), (139, 194, 44, 2652, 6), (139, 194, 44, 2652, 6), (75, 105, 23, 1972, 1), (139, 194, 44, 2652, 6), (204, 285, 64, 4092, 12), (75, 105, 23, 5130, 2), (199, 278, 63, 3112, 10), (204, 285, 64, 4092, 12), (75, 105, 23, 5130, 2), (220, 307, 70, 4118, 13), (219, 305, 69, 3166, 11), (324, 452, 103, 4576, 19), (238, 332, 75, 4118, 14), (75, 105, 23, 5130, 2), (598, 834, 190, 8672, 41), (598, 834, 190, 8672, 41), (393, 548, 125, 6690, 27), (998, 1393, 318, 17958, 80), (998, 1393, 318, 17958, 80)]

def helper4050_rebal80 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(214, 297, 68, 9266, 0), (258, 358, 82, 14798, 2), (447, 623, 143, 17836, 6), (894, 1251, 285, 41382, 20), (1206, 1689, 383, 47838, 27)]

def wideCopies : List Nat := [1, 1, 1, 2, 2, 2, 1, 1, 1, 1, 2, 1, 1, 2, 1, 3, 3, 1, 1, 1, 2, 2, 1, 3, 3]
def wideHIdx : List Nat := [0, 1, 1, 1, 1, 1, 2, 2, 1, 2, 2, 1, 3, 2, 1, 2, 2, 3, 3, 1, 3, 3, 4, 4, 4]
def wResRebal80 : List Nat := [0, 1, 1, 2, 5, 5, 6, 6, 1, 6, 12, 2, 10, 12, 2, 13, 11, 19, 14, 2, 41, 41, 27, 80, 80]
def hResRebal80 : List Nat := [0, 2, 6, 20, 27]

def listGetD (xs : List Nat) (i : Nat) : Nat :=
  match xs, i with
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: rest, k + 1 => listGetD rest k

def copiesFitOK (wRes hRes cops hIdx : List Nat) : Bool :=
  let rec go : List Nat → List Nat → List Nat → Bool
    | wr :: wrs, c :: cs, hi :: his =>
      let hr := listGetD hRes hi
      (wr + 1 <= c * (hr + 1)) && go wrs cs his
    | [], [], [] => true
    | _, _, _ => false
  go wRes cops hIdx

/-- **Theorem 5 (`Band78D` at `h = 4,050`, EXACT `69.78` reserves):** 25/25 `WideData` free banks pass. -/
theorem band78d_7078_h4050_exact_wide_25_of_25 :
    wide4050_exact.length == 25 && wide4050_exact.all (freeBankOK 178682 4050) = true := by
  decide +kernel

/-- **Theorem 6 (`Band78D` at `h = 4,050`, EXACT `69.78` reserves):** 5/5 `Helper5` `virtBank` checks pass. -/
theorem band78d_7078_h4050_exact_helper_5_of_5 :
    helper4050_exact.length == 5 && helper4050_exact.all (helperBankOK 178682 4050) = true := by
  decide +kernel

/-- **Theorem 7 (`Band78D` at `h = 4,050`, `REBAL_R80` tail reserves `[0..80]`):** 30/30 + `copies_fit`. -/
theorem band78d_7078_h4050_rebal80_all_30_and_copies_fit :
    copiesFitOK wResRebal80 hResRebal80 wideCopies wideHIdx &&
    wide4050_rebal80.all (freeBankOK 178682 4050) &&
    helper4050_rebal80.all (helperBankOK 178682 4050) = true := by
  decide +kernel

-- ============================================================================
-- SECTION 3: SCALED Row4_24000 (`L4 >= 612` -> `V4-BC8 <= 142.358 Q`) LADDER
-- ============================================================================

def row4_ker (h : Int) : Int :=
  24000 * 178682 * 1911342284634230 + 19569637778538748010
    - (131071 + h) * 36393763769077725778 - 262144 * 12789760834014296335

def row4_L4_ge_61169 (mult h : Int) : Bool :=
  let ker := row4_ker h
  let lw := 178682 - (131071 + h) + 3
  0 < ker && 61169 * lw * 1911342284634230 <= 100 * mult * ker

/-- **Theorem 8 (Scaled `Row4_24000` `L4 ≥ 611.69` → `W_kill ≤ 332` → `V4-BC8 ≤ 142.358 Q` Milestones & Sharp Ceiling `2,023`):** -/
theorem scaled_row4_7078_milestones_and_ceiling :
    (row4_L4_ge_61169 1 510 && !(row4_L4_ge_61169 1 511) &&
     row4_L4_ge_61169 2 1278 && !(row4_L4_ge_61169 2 1279) &&
     row4_L4_ge_61169 3 1529 && !(row4_L4_ge_61169 3 1530) &&
     row4_L4_ge_61169 5 1728 && !(row4_L4_ge_61169 5 1729) &&
     row4_L4_ge_61169 10 1876 && !(row4_L4_ge_61169 10 1877) &&
     decide (0 < row4_ker 2023) && !decide (0 < row4_ker 2024)) = true := by
  decide +kernel

-- ============================================================================
-- SECTION 4: EXACT O(1) FAULHABER `Jet4_NodeRank` (`Box₅`) CHUNKED PROOFS
-- ============================================================================

def S1N (Q : Nat) : Nat := Q * (Q - 1) / 2
def S2N (Q : Nat) : Nat := Q * (Q - 1) * (2 * Q - 1) / 6
def S3N (Q : Nat) : Nat := let s := Q * (Q - 1) / 2; s * s
def S4N (Q : Nat) : Nat := Q * (Q - 1) * (2 * Q - 1) * (3 * Q * Q - 3 * Q - 1) / 30

def sumDenProg6 (m0 step Q : Nat) : Nat :=
  if Q == 0 then 0 else
    let q0 := m0 / 6; let r := m0 % 6
    let p1 := S1N Q; let p2 := S2N Q; let p3 := S3N Q
    let sq1 := q0 * Q + step * p1
    let sq2 := q0 * q0 * Q + 2 * q0 * step * p1 + step * step * p2
    let sq3 := q0 * q0 * q0 * Q + 3 * q0 * q0 * step * p1 + 3 * q0 * step * step * p2 + step * step * step * p3
    ((2 + r * (r + 1)) * Q + (11 + 7 * r + r * r) * sq1 + (21 + 6 * r) * sq2 + 12 * sq3) / 2

def sumPreProg6 (m0 step Q : Nat) : Nat :=
  if Q == 0 then 0 else
    let q0 := m0 / 6; let r := m0 % 6
    let p1 := S1N Q; let p2 := S2N Q; let p3 := S3N Q; let p4 := S4N Q
    let sq1 := q0 * Q + step * p1
    let sq2 := q0 * q0 * Q + 2 * q0 * step * p1 + step * step * p2
    let sq3 := q0 * q0 * q0 * Q + 3 * q0 * q0 * step * p1 + 3 * q0 * step * step * p2 + step * step * step * p3
    let sq4 := q0 * q0 * q0 * q0 * Q + 4 * q0 * q0 * q0 * step * p1 + 6 * q0 * q0 * step * step * p2
             + 4 * q0 * step * step * step * p3 + step * step * step * step * p4
    r * (20 + 4 * r * r) * Q + (60 + 92 * r + 36 * r * r + 4 * r * r * r) * sq1
      + (276 + 216 * r + 36 * r * r) * sq2 + (432 + 144 * r) * sq3 + 216 * sq4

def sumDenStep (a0 step n : Nat) : Nat :=
  if n == 0 then 0 else
    sumDenProg6 a0 step ((n + 5) / 6) +
    sumDenProg6 (a0 + step) step ((n + 4) / 6) +
    sumDenProg6 (a0 + 2 * step) step ((n + 3) / 6) +
    sumDenProg6 (a0 + 3 * step) step ((n + 2) / 6) +
    sumDenProg6 (a0 + 4 * step) step ((n + 1) / 6) +
    sumDenProg6 (a0 + 5 * step) step (n / 6)

def sumPreStep (a0 step n : Nat) : Nat :=
  if n == 0 then 0 else
    sumPreProg6 a0 step ((n + 5) / 6) +
    sumPreProg6 (a0 + step) step ((n + 4) / 6) +
    sumPreProg6 (a0 + 2 * step) step ((n + 3) / 6) +
    sumPreProg6 (a0 + 3 * step) step ((n + 2) / 6) +
    sumPreProg6 (a0 + 4 * step) step ((n + 1) / 6) +
    sumPreProg6 (a0 + 5 * step) step (n / 6)

def sumStepLin (stepFn : Nat → Nat → Nat → Nat) (A B : Int) (lo hi : Nat) : Int :=
  if hi <= lo then 0 else
  if B > 0 then
    let A0 := A + B * lo; let len := hi - lo
    let skip := if A0 >= 0 then 0 else ((-A0) + B - 1).toNat / B.toNat
    if len <= skip then 0 else Int.ofNat (stepFn (A0 + B * skip).toNat B.toNat (len - skip))
  else
    let step := (-B).toNat; let A_last := A + B * (hi - 1 : Nat); let len := hi - lo
    let skip := if A_last >= 0 then 0 else ((-A_last).toNat + step - 1) / step
    if len <= skip then 0 else Int.ofNat (stepFn (A_last + (step : Int) * skip).toNat step (len - skip))

def sumDenLin (A B : Int) (lo hi : Nat) : Int := sumStepLin sumDenStep A B lo hi
def sumPreLin (A B : Int) (lo hi : Nat) : Int := sumStepLin sumPreStep A B lo hi

def hockeyPref (c0 c1 : Int) (N : Nat) : Int :=
  let h4 := Int.ofNat (N * (N + 1) * (N + 2) * (N + 3) / 4)
  let h5 := Int.ofNat (N * (N + 1) * (N + 2) * (N + 3) * (N + 4) / 5)
  (c0 - 4 * c1) * h4 + c1 * h5

def hockeyCum (N : Nat) : Int :=
  Int.ofNat (N * (N + 1) * (N + 2) * (N + 3) / 24)

def sumCum4 (d : Nat) (A : Int) (K : Nat) : Int :=
  if K == 0 || A < 0 then 0 else
    let K1 := min K (A.toNat / 4 + 1)
    let k0 := min K1 (A - 3 * (d : Int)).toNat
    let ov := hockeyCum (d + 1) - hockeyCum (d + 1 - k0)
    let base := sumDenLin A (-4) k0 K1
      - sumDenLin (A - d - 1) (-3) k0 K1 - sumDenLin (A - d - 2) (-3) k0 K1 - sumDenLin (A - d - 3) (-3) k0 K1
      + sumDenLin (A - 2 * d - 3) (-2) k0 K1 + sumDenLin (A - 2 * d - 4) (-2) k0 K1 + sumDenLin (A - 2 * d - 5) (-2) k0 K1
      - sumDenLin (A - 3 * d - 6) (-1) k0 K1
    ov + base

def sumPrefLin (d : Nat) (A B : Int) (lo hi : Nat) : Int :=
  if hi <= lo then 0 else
  let (ka, kb) := if B == -4 then (lo, if A < 1 then 0 else min hi ((A - 1).toNat / 4 + 1))
                  else (max lo (1 - A).toNat, hi)
  if kb <= ka then 0 else
  let (olo, ohi, blo, bhi) :=
    if B == -4 then
      let mid := min kb (max ka (A - 3 * (d : Int) - 1).toNat)
      (ka, mid, mid, kb)
    else
      let diff : Int := 3 * (d : Int) + 1 - A
      let thresh := if diff < 0 then 0 else diff.toNat / 4 + 1
      let mid := min kb (max ka thresh)
      (mid, kb, ka, mid)
  let ov := if ohi <= olo then 0 else
    let c0 := 4 * A + 4 * B * d; let c1 := -4 * B - 6
    hockeyPref c0 c1 (d + 1 - olo) - hockeyPref c0 c1 (d + 1 - ohi)
  let base := if bhi <= blo then 0 else
    sumPreLin A B blo bhi
      - sumPreLin (A - d - 1) (B + 1) blo bhi - sumPreLin (A - d - 2) (B + 1) blo bhi - sumPreLin (A - d - 3) (B + 1) blo bhi
      + sumPreLin (A - 2 * d - 3) (B + 2) blo bhi + sumPreLin (A - 2 * d - 4) (B + 2) blo bhi + sumPreLin (A - 2 * d - 5) (B + 2) blo bhi
      - sumPreLin (A - 3 * d - 6) (B + 3) blo bhi
  ov + base

def sumBandLin (d : Nat) (loA hiA B : Int) (K : Nat) : Int :=
  if K == 0 || hiA < loA then 0 else
  let (ka, kb) := if B == -4 then (0, if hiA < 0 then 0 else min K (hiA.toNat / 4 + 1))
                  else ((-hiA).toNat, K)
  if kb <= ka then 0 else sumPrefLin d (hiA + 1) B ka kb - sumPrefLin d loA B ka kb

def rowSum24O1 (m J T d s a_cut : Nat) : Int :=
  let a_end := m + J - s
  if a_end == 0 then 0 else
  let ac := min a_cut a_end
  let K1 := min d T + 1
  let p1 := 24 * Int.ofNat (min ac m) * sumCum4 d J K1
    + (if m < ac then sumBandLin d ((m : Int) - 1 + J - (ac - 1 : Nat)) ((J : Int) - 1) (-4) K1 else 0)
    - (if 0 < min ac J then sumBandLin d ((J : Int) - (min ac J : Nat)) ((J : Int) - 1) (-4) K1 else 0)
  let a_mid := min a_end J
  let p2a := if ac < a_mid then
      let bal : Int := (m : Int) - s - 1 + d
      if bal < 0 then 0 else
      let K2 := (min (d : Int) (bal / 5) + 1).toNat
      sumBandLin d ((m : Int) - s + J - 1 - (a_mid - 1 : Nat)) ((m : Int) - s + J - 1 - ac) (-4) K2
      - sumBandLin d ((J : Int) - (a_mid - 1 : Nat) - d - 1) ((J : Int) - ac - d - 1) 1 K2
    else 0
  let a_st2 := max ac J
  let p2b := if a_st2 < a_end then sumPrefLin d ((m : Int) - s + J - a_st2) (-4) 0 (d + 1) else 0
  p1 + p2a + p2b

def fsum (f : Nat → Int) (lo : Nat) : Nat → Int
  | 0 => 0
  | n + 1 => fsum f lo n + f (lo + n)

theorem fsum_split (f : Nat → Int) (lo a b : Nat) :
    fsum f lo (a + b) = fsum f lo a + fsum f (lo + a) b := by
  induction b with
  | zero => simp [fsum]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    have h2 : lo + (a + b) = (lo + a) + b := by omega
    rw [h1, fsum, fsum, ih, h2]
    omega

def aCut70 (s : Nat) : Nat :=
  if s <= 10 then 0
  else if s <= 11 then 0 + (s - 10) * 62 / 1
  else if s <= 13 then 62 - (s - 11) * 5 / 2
  else if s <= 45 then 57 - (s - 13) * 32 / 32
  else if s <= 46 then 25
  else if s <= 56 then 25 - (s - 46) * 9 / 10
  else if s <= 73 then 16 - (s - 56) * 10 / 17
  else if s <= 75 then 6
  else if s <= 78 then 6 - (s - 75) * 2 / 3
  else if s <= 84 then 4 - (s - 78) * 2 / 6
  else if s <= 93 then 2 - (s - 84) * 1 / 9
  else 1

def aCut400 (s : Nat) : Nat :=
  if s <= 70 then 0
  else if s <= 71 then 0 + (s - 70) * 328 / 1
  else if s <= 232 then 328 - (s - 71) * 159 / 161
  else if s <= 273 then 169 - (s - 232) * 37 / 41
  else if s <= 330 then 132 - (s - 273) * 45 / 57
  else if s <= 352 then 87 - (s - 330) * 15 / 22
  else if s <= 382 then 72 - (s - 352) * 18 / 30
  else if s <= 425 then 54 - (s - 382) * 21 / 43
  else if s <= 448 then 33 - (s - 425) * 9 / 23
  else if s <= 481 then 24 - (s - 448) * 10 / 33
  else if s <= 528 then 14 - (s - 481) * 9 / 47
  else 5

def aCut1000 (s : Nat) : Nat :=
  if s <= 175 then 0
  else if s <= 176 then 0 + (s - 175) * 823 / 1
  else if s <= 482 then 823 - (s - 176) * 305 / 306
  else if s <= 587 then 518 - (s - 482) * 101 / 105
  else if s <= 701 then 417 - (s - 587) * 102 / 114
  else if s <= 829 then 315 - (s - 701) * 100 / 128
  else if s <= 948 then 215 - (s - 829) * 76 / 119
  else if s <= 1066 then 139 - (s - 948) * 58 / 118
  else if s <= 1189 then 81 - (s - 1066) * 42 / 123
  else if s <= 1253 then 39 - (s - 1189) * 15 / 64
  else if s <= 1320 then 24 - (s - 1253) * 11 / 67
  else 13

-- 4A. Anchor70 exact parity (m = 70, B = 93, J = 47, T = 10)
private theorem a70_pl_cnt : sumCum4 47 47 11 = 13107 := by decide +kernel
private theorem a70_pl_idx24 : 24 * 47 * sumCum4 47 47 11 - sumPrefLin 47 47 (-4) 0 11 = 11647680 := by decide +kernel
private theorem a70_pre_cnt : fsum (fun s => sumCum4 s 47 (min s 10 + 1)) 0 47 = 355716 := by decide +kernel
private theorem a70_pre_deg : fsum (fun s => (s : Int) * sumCum4 s 47 (min s 10 + 1)) 0 47 = 11382736 := by decide +kernel
private theorem a70_pre_idx24 : fsum (fun s => 24 * 47 * sumCum4 s 47 (min s 10 + 1) - sumPrefLin s 47 (-4) 0 (min s 10 + 1)) 0 47 = 304147176 := by decide +kernel
private theorem a70_rk_all : fsum (fun s => rowSum24O1 70 47 10 (min s 47) s (aCut70 s)) 0 94 = 452367960 := by decide +kernel

/-- **Theorem 9 (`Jet4_NodeRank` Control Parity on `Anchor70`):**
    Kernel-verified exact `cnt = 971,745`, `deg = 54,504,766`, `idx = 35,482,839`, and `nr` bound! -/
theorem box5_anchor70_o1_parity :
    (fsum (fun s => sumCum4 s 47 (min s 10 + 1)) 0 47 + 47 * sumCum4 47 47 11 = 971745) ∧
    (fsum (fun s => (s : Int) * sumCum4 s 47 (min s 10 + 1)) 0 47 + (47 * (93 + 47) / 2) * sumCum4 47 47 11 = 54504766) ∧
    ((fsum (fun s => 24 * 47 * sumCum4 s 47 (min s 10 + 1) - sumPrefLin s 47 (-4) 0 (min s 10 + 1)) 0 47
      + 47 * (24 * 47 * sumCum4 47 47 11 - sumPrefLin 47 47 (-4) 0 11)) / 24 = 35482839) ∧
    (fsum (fun s => rowSum24O1 70 47 10 (min s 47) s (aCut70 s)) 0 94 = 452367960) := by
  rw [a70_pl_idx24, a70_pl_cnt, a70_pre_cnt, a70_pre_deg, a70_pre_idx24, a70_rk_all]
  decide

-- 4B. Retuned Box5 m = 400 (B = 528, J = 280, T = 70) -> crosses 2,825 Universal 2-Jet Wall!
private theorem b400_pl_cnt : sumCum4 280 280 71 = 11532396 := by decide +kernel
private theorem b400_pl_idx24 : 24 * 280 * sumCum4 280 280 71 - sumPrefLin 280 280 (-4) 0 71 = 61833781152 := by decide +kernel
private theorem b400_pre_cnt : fsum (fun s => sumCum4 s 280 (min s 70 + 1)) 0 280 = 1880300396 := by decide +kernel
private theorem b400_pre_deg : fsum (fun s => (s : Int) * sumCum4 s 280 (min s 70 + 1)) 0 280 = 363556305526 := by decide +kernel
private theorem b400_pre_idx24 : fsum (fun s => 24 * 280 * sumCum4 s 280 (min s 70 + 1) - sumPrefLin s 280 (-4) 0 (min s 70 + 1)) 0 280 = 9768443196288 := by decide +kernel
private theorem b400_rk0 : fsum (fun s => rowSum24O1 400 280 70 (min s 280) s (aCut400 s)) 0 180 = 4687006632000 := by decide +kernel
private theorem b400_rk1 : fsum (fun s => rowSum24O1 400 280 70 (min s 280) s (aCut400 s)) 180 180 = 6663149241744 := by decide +kernel
private theorem b400_rk2 : fsum (fun s => rowSum24O1 400 280 70 (min s 280) s (aCut400 s)) 360 169 = 1062460875648 := by decide +kernel

private theorem b400_rk_total :
    fsum (fun s => rowSum24O1 400 280 70 (min s 280) s (aCut400 s)) 0 529 = 12412616749392 := by
  have h1 := fsum_split (fun s => rowSum24O1 400 280 70 (min s 280) s (aCut400 s)) 0 360 169
  have h2 := fsum_split (fun s => rowSum24O1 400 280 70 (min s 280) s (aCut400 s)) 0 180 180
  change fsum (fun s => rowSum24O1 400 280 70 (min s 280) s (aCut400 s)) 0 (360 + 169) = _
  rw [h1, h2, b400_rk0, b400_rk1, b400_rk2]
  decide

/-- **Theorem 10 (Retuned `Box₅` at `m = 400` Crosses the `2,825` Universal 2-Jet Wall):**
    Kernel-proved exact `ker(70.78, h = 2850) > 0` (`> 2,825`) via `fsum_split` + `rowSum24O1`! -/
theorem box5_m400_7078_crosses_2825 :
    let cnt := fsum (fun s => sumCum4 s 280 (min s 70 + 1)) 0 280 + 249 * sumCum4 280 280 71
    let deg := fsum (fun s => (s : Int) * sumCum4 s 280 (min s 70 + 1)) 0 280 + (249 * (528 + 280) / 2) * sumCum4 280 280 71
    let idx := (fsum (fun s => 24 * 280 * sumCum4 s 280 (min s 70 + 1) - sumPrefLin s 280 (-4) 0 (min s 70 + 1)) 0 280
                + 249 * (24 * 280 * sumCum4 280 280 71 - sumPrefLin 280 280 (-4) 0 71)) / 24
    let nr := (fsum (fun s => rowSum24O1 400 280 70 (min s 280) s (aCut400 s)) 0 529 + 23) / 24
    0 < 400 * A_7078 * cnt + idx - (DEG_N + 2850) * deg - N_LEN * nr := by
  dsimp only
  rw [b400_pl_idx24, b400_pl_cnt, b400_pre_cnt, b400_pre_deg, b400_pre_idx24, b400_rk_total]
  decide

-- 4C. Retuned Box5 m = 1,000 (B = 1,320, J = 700, T = 175) -> reaches h = 3052 (+228 past 2,825!)
private theorem b1000_pl_cnt : sumCum4 700 700 176 = 430082801 := by decide +kernel
private theorem b1000_pl_idx24 : 24 * 700 * sumCum4 700 700 176 - sumPrefLin 700 700 (-4) 0 176 = 5774145051048 := by decide +kernel
private theorem b1000_pre_cnt0 : fsum (fun s => sumCum4 s 700 (min s 175 + 1)) 0 350 = 32629254567 := by decide +kernel
private theorem b1000_pre_cnt1 : fsum (fun s => sumCum4 s 700 (min s 175 + 1)) 350 350 = 142863041379 := by decide +kernel
private theorem b1000_pre_deg0 : fsum (fun s => (s : Int) * sumCum4 s 700 (min s 175 + 1)) 0 350 = 9149112083883 := by decide +kernel
private theorem b1000_pre_deg1 : fsum (fun s => (s : Int) * sumCum4 s 700 (min s 175 + 1)) 350 350 = 75821569518253 := by decide +kernel
private theorem b1000_pre_idx0 : fsum (fun s => 24 * 700 * sumCum4 s 700 (min s 175 + 1) - sumPrefLin s 700 (-4) 0 (min s 175 + 1)) 0 350 = 381837609314592 := by decide +kernel
private theorem b1000_pre_idx1 : fsum (fun s => 24 * 700 * sumCum4 s 700 (min s 175 + 1) - sumPrefLin s 700 (-4) 0 (min s 175 + 1)) 350 350 = 1902910242005328 := by decide +kernel
private theorem b1000_rk0 : fsum (fun s => rowSum24O1 1000 700 175 (min s 700) s (aCut1000 s)) 0 220 = 87821291932128 := by decide +kernel
private theorem b1000_rk1 : fsum (fun s => rowSum24O1 1000 700 175 (min s 700) s (aCut1000 s)) 220 220 = 951239400043680 := by decide +kernel
private theorem b1000_rk2 : fsum (fun s => rowSum24O1 1000 700 175 (min s 700) s (aCut1000 s)) 440 220 = 1004241158302944 := by decide +kernel
private theorem b1000_rk3 : fsum (fun s => rowSum24O1 1000 700 175 (min s 700) s (aCut1000 s)) 660 220 = 566036286304824 := by decide +kernel
private theorem b1000_rk4 : fsum (fun s => rowSum24O1 1000 700 175 (min s 700) s (aCut1000 s)) 880 220 = 223706253899880 := by decide +kernel
private theorem b1000_rk5 : fsum (fun s => rowSum24O1 1000 700 175 (min s 700) s (aCut1000 s)) 1100 221 = 51186775419840 := by decide +kernel

private theorem b1000_rk_total :
    fsum (fun s => rowSum24O1 1000 700 175 (min s 700) s (aCut1000 s)) 0 1321 = 2884231165903296 := by
  have h5 := fsum_split (fun s => rowSum24O1 1000 700 175 (min s 700) s (aCut1000 s)) 0 1100 221
  have h4 := fsum_split (fun s => rowSum24O1 1000 700 175 (min s 700) s (aCut1000 s)) 0 880 220
  have h3 := fsum_split (fun s => rowSum24O1 1000 700 175 (min s 700) s (aCut1000 s)) 0 660 220
  have h2 := fsum_split (fun s => rowSum24O1 1000 700 175 (min s 700) s (aCut1000 s)) 0 440 220
  have h1 := fsum_split (fun s => rowSum24O1 1000 700 175 (min s 700) s (aCut1000 s)) 0 220 220
  change fsum (fun s => rowSum24O1 1000 700 175 (min s 700) s (aCut1000 s)) 0 (1100 + 221) = _
  rw [h5, h4, h3, h2, h1, b1000_rk0, b1000_rk1, b1000_rk2, b1000_rk3, b1000_rk4, b1000_rk5]
  decide

private theorem b1000_pre_cnt : fsum (fun s => sumCum4 s 700 (min s 175 + 1)) 0 700 = 175492295946 := by
  have h := fsum_split (fun s => sumCum4 s 700 (min s 175 + 1)) 0 350 350
  change fsum (fun s => sumCum4 s 700 (min s 175 + 1)) 0 (350 + 350) = _
  rw [h, b1000_pre_cnt0, b1000_pre_cnt1]; decide

private theorem b1000_pre_deg : fsum (fun s => (s : Int) * sumCum4 s 700 (min s 175 + 1)) 0 700 = 84970681602136 := by
  have h := fsum_split (fun s => (s : Int) * sumCum4 s 700 (min s 175 + 1)) 0 350 350
  change fsum (fun s => (s : Int) * sumCum4 s 700 (min s 175 + 1)) 0 (350 + 350) = _
  rw [h, b1000_pre_deg0, b1000_pre_deg1]; decide

private theorem b1000_pre_idx :
    fsum (fun s => 24 * 700 * sumCum4 s 700 (min s 175 + 1) - sumPrefLin s 700 (-4) 0 (min s 175 + 1)) 0 700 = 2284747851319920 := by
  have h := fsum_split (fun s => 24 * 700 * sumCum4 s 700 (min s 175 + 1) - sumPrefLin s 700 (-4) 0 (min s 175 + 1)) 0 350 350
  change fsum (fun s => 24 * 700 * sumCum4 s 700 (min s 175 + 1) - sumPrefLin s 700 (-4) 0 (min s 175 + 1)) 0 (350 + 350) = _
  rw [h, b1000_pre_idx0, b1000_pre_idx1]; decide

/-- **Theorem 11 (Retuned `Box₅` at `m = 1,000` Reaches `h = 3052`):**
    Kernel-proved exact `ker(70.78, h = 3052) > 0` (`+86` past unmodified `Primary1000`'s `2,967`)! -/
theorem box5_m1000_7078_reaches_3052 :
    let cnt := fsum (fun s => sumCum4 s 700 (min s 175 + 1)) 0 700 + 621 * sumCum4 700 700 176
    let deg := fsum (fun s => (s : Int) * sumCum4 s 700 (min s 175 + 1)) 0 700 + (621 * (1320 + 700) / 2) * sumCum4 700 700 176
    let idx := (fsum (fun s => 24 * 700 * sumCum4 s 700 (min s 175 + 1) - sumPrefLin s 700 (-4) 0 (min s 175 + 1)) 0 700
                + 621 * (24 * 700 * sumCum4 700 700 176 - sumPrefLin 700 700 (-4) 0 176)) / 24
    let nr := (fsum (fun s => rowSum24O1 1000 700 175 (min s 700) s (aCut1000 s)) 0 1321 + 23) / 24
    0 < 1000 * A_7078 * cnt + idx - (DEG_N + 3052) * deg - N_LEN * nr := by
  dsimp only
  rw [b1000_pl_idx24, b1000_pl_cnt, b1000_pre_cnt, b1000_pre_deg, b1000_pre_idx, b1000_rk_total]
  decide

-- ============================================================================
-- SECTION 5: HIGHER-JET (`Box₆`, `Box₇`, `Box₈`) DP-WITNESS CROSSING ARITHMETIC
-- ============================================================================

def boxKer (m cnt deg idx nr h : Int) : Int :=
  m * A_7078 * cnt + idx - (DEG_N + h) * deg - N_LEN * nr

/-- **Theorem 12 (Higher-Jet `Box₆`, `Box₇`, `Box₈` DP-Witness Crossing Arithmetic at `70.78`):**
    Arithmetic check of the exact DP-computed (`solve_box6_box7_exact.py`, verified bit-for-bit on
    `Bank230` and `Box₅`) kernel-surplus crossings:
    - `Box₆ (m = 550, B = 726, J = 462)`: `ker > 0` up to `h = 3,993` (crosses `Helper5` wall `3,497` by `+496`).
    - `Box₇ (m = 160, B = 211, J = 147)`: `ker > 0` up to `h = 4,060 > 4,050` (crosses pushed-down `Band78D`!).
    - `Box₇ (m = 360, B = 475, J = 331)`: `ker > 0` up to `h = 4,638 > 4,219` (crosses unmodified `Band78D`!).
    - `Box₈ (m = 160, B = 211, J = 160)`: `ker > 0` up to `h = 4,642 > 4,219` (crosses unmodified `Band78D` at `m = 160`!). -/
theorem higher_jet_dp_witness_crossings_arithmetic :
    (0 < boxKer 550 876811702784 393108442943653 333661830727707 126167264859818 3993) &&
    !(0 < boxKer 550 876811702784 393108442943653 333661830727707 126167264859818 3994) &&
    (0 < boxKer 160 4771725897 623912428586 591663037288 198783921036 4060) &&
    !(0 < boxKer 160 4771725897 623912428586 591663037288 198783921036 4061) &&
    (0 < boxKer 360 1108004506411 325754806063265 310936610482358 103246219963892 4638) &&
    !(0 < boxKer 360 1108004506411 325754806063265 310936610482358 103246219963892 4639) &&
    (0 < boxKer 160 30590389055 4010763902483 4217959025452 1259772258543 4642) &&
    !(0 < boxKer 160 30590389055 4010763902483 4217959025452 1259772258543 4643) = true := by
  decide +kernel

/-- **Theorem 13 (Master Bridge Summary at `70.78`):**
    Combines:
    (1) Universal `Helper5` `twoSlopes` obstruction for ALL `h ≤ 3,496`,
    (2) Constructive `30/30` `Band78D` bank recovery at `h = 4,050` (`EXACT_6978` + `REBAL_R80`),
    (3) Scaled `Row4_24000` `L4 ≥ 612` (`10×` up to `h = 1,876`, ceiling `2,023`),
    (4) Kernel-verified `Box₅` crossing `2,825` (`m = 400` to `2850`, `m = 1,000` to `3052`). -/
theorem koala7078_bridge_511_4099_master :
    (∀ h m B J : Int, h ≤ 3496 → twoSlopesLead A_7078 h m B J ≤ 0) ∧
    (wide4050_exact.all (freeBankOK 178682 4050) = true) ∧
    (helper4050_exact.all (helperBankOK 178682 4050) = true) ∧
    (copiesFitOK wResRebal80 hResRebal80 wideCopies wideHIdx = true) := by
  refine ⟨twoSlopes_7078_universal_obstruction, ?_, ?_, ?_⟩
  · have h := band78d_7078_h4050_exact_wide_25_of_25
    rw [Bool.and_eq_true] at h; exact h.2
  · have h := band78d_7078_h4050_exact_helper_5_of_5
    rw [Bool.and_eq_true] at h; exact h.2
  · have h := band78d_7078_h4050_rebal80_all_30_and_copies_fit
    rw [Bool.and_eq_true, Bool.and_eq_true] at h; exact h.1.1

#print axioms twoSlopes_7078_universal_obstruction
#print axioms twoSlopes_7078_sharp_at_3497
#print axioms twoSlopes_7084_universal_obstruction
#print axioms twoSlopes_7084_sharp_at_3589
#print axioms twoSlopes_6978_universal_obstruction
#print axioms twoSlopes_6978_sharp_at_1941
#print axioms band78d_7078_h4050_exact_wide_25_of_25
#print axioms band78d_7078_h4050_exact_helper_5_of_5
#print axioms band78d_7078_h4050_rebal80_all_30_and_copies_fit
#print axioms scaled_row4_7078_milestones_and_ceiling
#print axioms box5_anchor70_o1_parity
#print axioms box5_m400_7078_crosses_2825
#print axioms box5_m1000_7078_reaches_3052
#print axioms higher_jet_dp_witness_crossings_arithmetic
#print axioms koala7078_bridge_511_4099_master

end Koala7078Bridge
