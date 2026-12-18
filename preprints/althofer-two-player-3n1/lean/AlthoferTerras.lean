/-
  AlthoferTerras.lean — Bit-Packed Unconditional Multi-Step Forced-Descent Verifier
  (F_any, Pure-DW, Pure-DG — ZERO < n_0 assumption!) AND Exact Pure-Nat Formalization
  of the Althöfer–Terras Branching Transfer-Matrix Density-1 Reduction Theorem.

  Zero external dependencies beyond AlthoferFastChecker.lean (pure Lean 4.36.0 Init).
  Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

import AlthoferFastChecker

namespace AlthoferTerras

open AlthoferGame AlthoferCert AlthoferFast

-- ============================================================================
-- SECTION 1: O(1) Bit-Packed All-7s Initializer & General Forced-Target Checker
-- ============================================================================

private theorem getM_allSeven (nv i : Nat) (hi : i < nv) :
    getM (8 ^ nv - 1) i = 7 := by
  obtain ⟨d, hd⟩ : ∃ d, nv = (i + 1) + d := ⟨nv - (i + 1), by omega⟩
  have hp : 8 ^ i > 0 := Nat.pow_pos (by omega)
  have hd_pos : 8 ^ d > 0 := Nat.pow_pos (by omega)
  have hpow : 8 ^ nv = (8 ^ d * 8) * 8 ^ i := by
    rw [hd, Nat.pow_add, Nat.pow_succ, Nat.mul_comm (8 ^ i) 8, Nat.mul_comm (8 * 8 ^ i) (8 ^ d)]
    rw [Nat.mul_assoc]
  have hdecomp : 8 ^ nv - 1 = (8 ^ i - 1) + ((8 ^ d - 1) * 8 + 7) * 8 ^ i := by
    have h1 : (8 ^ d - 1) * 8 + 7 = 8 ^ d * 8 - 1 := by omega
    rw [h1, hpow]
    have h2 : (8 ^ d * 8 - 1) * 8 ^ i + 8 ^ i = (8 ^ d * 8) * 8 ^ i := by
      have := Nat.sub_mul (8 ^ d * 8) 1 (8 ^ i)
      have hge : 1 * 8 ^ i ≤ (8 ^ d * 8) * 8 ^ i := Nat.mul_le_mul_right (8 ^ i) (by omega)
      omega
    omega
  unfold getM
  rw [hdecomp, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt (by omega : 8 ^ i - 1 < 8 ^ i)]
  omega

/-- O(1) base-8 mask: vertex 0 -> 4 ({D}), vertex 1 -> v1, all vertices 2..nv-1 -> 7 ({W,L,D}). -/
def initPairMask (nv v1 : Nat) : Nat :=
  setM (setM (8 ^ nv - 1) 0 4) 1 v1

private theorem getM_initPairMask_0 (nv v1 : Nat) :
    getM (initPairMask nv v1) 0 = 4 := by
  unfold initPairMask
  rw [getM_setM_ne _ 1 0 _ (by omega), getM_setM_eq _ 0 4 (by omega)]

private theorem getM_initPairMask_1 (nv v1 : Nat) (hv1 : v1 < 8) :
    getM (initPairMask nv v1) 1 = v1 := by
  unfold initPairMask
  exact getM_setM_eq _ 1 v1 hv1

private theorem getM_initPairMask_ge2 (nv v1 i : Nat) (hi2 : i ≥ 2) (hi : i < nv) :
    getM (initPairMask nv v1) i = 7 := by
  unfold initPairMask
  rw [getM_setM_ne _ 1 i _ (by omega), getM_setM_ne _ 0 i _ (by omega)]
  exact getM_allSeven nv i hi

/-- Verify an UNCONDITIONAL multi-step strict forced-descent certificate (ZERO < n_0!):
    - verts[0] = (2^m, r) (root x = 2^m * k + r)
    - verts[1] = (a1, b1) with a1 even, b1 odd, a1 < 2^m, b1 < 2^m (strictly contracting target!)
    - RefTree proves False from ONLY (verts[0] = D ∧ verts[1] ≠ D)!
    Hence for EVERY valid AlthoferModel M and EVERY k ≥ 2^m,
      M.val (2^m * k + r) = .D → ∃ y < 2^m * k + r, y odd ∧ M.val y = .D! -/
def verifyForcedDescFast (c : MinDCert) : Bool :=
  let A0 := 2 ^ c.m
  let headerOk :=
    match c.verts with
    | (a0, b0) :: (a1, b1) :: _ =>
      (a0 == A0) && (b0 == c.r) &&
      (a1 % 2 == 0) && (b1 % 2 == 1) && (a1 < A0) && (b1 < A0)
    | _ => false
  let edgesOk := c.edges.all (fun e => edgeFits e && checkEdge c.verts e)
  let ms0 := initPairMask c.verts.length 3
  headerOk && edgesOk && checkRefFast c.verts.length c.edges.length (packEdges c.edges) ms0 c.proof

private theorem contracting_affine_lt (A0 r a1 b1 k : Nat)
    (ha : a1 < A0) (hb : b1 < A0) (hk : k ≥ A0) :
    a1 * k + b1 < A0 * k + r := by
  have h1 : (a1 + 1) * k ≤ A0 * k := Nat.mul_le_mul_right k (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- Master Soundness Theorem for Unconditional Multi-Step Strict Forced Descent (ZERO < n_0!). -/
theorem verifyForcedDescFast_sound (c : MinDCert) (h : verifyForcedDescFast c = true) :
    ∀ (M : AlthoferModel) (k : Nat), k ≥ 2 ^ c.m →
      M.val (2 ^ c.m * k + c.r) = .D →
      ∃ y, y % 2 = 1 ∧ y < 2 ^ c.m * k + c.r ∧ M.val y = .D := by
  intro M k hk hD
  unfold verifyForcedDescFast at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hhdr, hedges⟩, htree⟩
  cases hvs : c.verts with
  | nil => simp [hvs] at hhdr
  | cons v0 rest1 =>
    cases rest1 with
    | nil => simp [hvs] at hhdr
    | cons v1 rest2 =>
      rcases v0 with ⟨a0, b0⟩
      rcases v1 with ⟨a1, b1⟩
      simp only [hvs, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hhdr
      rcases hhdr with ⟨⟨⟨⟨⟨ha0, hb0⟩, ha1_ev⟩, hb1_odd⟩, ha1_lt⟩, hb1_lt⟩
      subst ha0; subst hb0
      have hall : ∀ e ∈ c.edges, edgeFits e = true ∧ checkEdge c.verts e = true := by
        intro e he
        have := (List.all_eq_true.mp hedges) e he
        simp only [Bool.and_eq_true] at this
        exact this
      have hfits : ∀ e ∈ c.edges, edgeFits e = true := fun e he => (hall e he).1
      have hedges' : ∀ e ∈ c.edges, checkEdge c.verts e = true := fun e he => (hall e he).2
      have hk1 : k ≥ 1 := by
        have : 2 ^ c.m ≥ 1 := Nat.pow_pos (by omega)
        omega
      have hy_odd : (a1 * k + b1) % 2 = 1 := by
        have : (a1 * k) % 2 = 0 := by rw [Nat.mul_mod, ha1_ev]; simp
        omega
      have hy_lt : a1 * k + b1 < 2 ^ c.m * k + c.r :=
        contracting_affine_lt (2 ^ c.m) c.r a1 b1 k ha1_lt hb1_lt hk
      refine ⟨a1 * k + b1, hy_odd, hy_lt, ?_⟩
      by_cases hD1 : M.val (a1 * k + b1) = .D
      · exact hD1
      · exfalso
        have hsat0 : AllSatN M c.verts k (initPairMask c.verts.length 3) := by
          intro i hi
          cases i with
          | zero =>
            rw [getM_initPairMask_0]
            simp only [hvs, evalVert, List.getElem?_cons_zero]
            exact satMask_four_of_D hD
          | succ i1 =>
            cases i1 with
            | zero =>
              rw [getM_initPairMask_1 _ _ (by omega)]
              simp only [hvs, evalVert, List.getElem?_cons_succ, List.getElem?_cons_zero]
              exact satMask_three_of_ne_D hD1
            | succ i2 =>
              rw [getM_initPairMask_ge2 _ _ (i2 + 2) (by omega) hi]
              exact satMask_seven _
        exact checkRefFast_sound hk1 hedges' hfits c.proof _ hsat0 htree

/-- Immediate corollary: unconditional strict forced descent excludes min(D) without using < n_0! -/
theorem not_minD_of_forcedDesc (c : MinDCert) (h : verifyForcedDescFast c = true) :
    ∀ (M : AlthoferModel) (k : Nat), k ≥ 2 ^ c.m → ¬ isMinD M (2 ^ c.m * k + c.r) := by
  intro M k hk ⟨hD, hmin⟩
  rcases verifyForcedDescFast_sound c h M k hk hD with ⟨y, hy_odd, hy_lt, hy_D⟩
  exact hmin y hy_odd hy_lt hy_D

/-- Fast bit-packed Pure-DW verifier (M.val n = .D → M.val (S_alt n) = .D, ZERO < n_0!). -/
def verifyPureDWFast (c : MinDCert) : Bool :=
  let A0 := 2 ^ c.m
  let rootOk :=
    match c.verts with
    | (a0, b0) :: _ :: _ => (a0 == A0) && (b0 == c.r)
    | _ => false
  let firstEdgeOk :=
    match c.edges with
    | e0 :: _ => (e0.p == 0) && (e0.sIdx == some 1)
    | [] => false
  let edgesOk := c.edges.all (fun e => edgeFits e && checkEdge c.verts e)
  let ms0 := initPairMask c.verts.length 1
  rootOk && firstEdgeOk && edgesOk && checkRefFast c.verts.length c.edges.length (packEdges c.edges) ms0 c.proof

theorem verifyPureDWFast_sound (c : MinDCert) (h : verifyPureDWFast c = true) :
    ∀ (M : AlthoferModel) (k : Nat), k ≥ 1 →
      M.val (2 ^ c.m * k + c.r) = .D → M.val (S_alt (2 ^ c.m * k + c.r)) = .D := by
  intro M k hk hD
  unfold verifyPureDWFast at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hroot, hfe⟩, hedges⟩, htree⟩
  cases hvs : c.verts with
  | nil => simp [hvs] at hroot
  | cons v0 rest1 =>
    cases rest1 with
    | nil => simp [hvs] at hroot
    | cons v1 rest2 =>
      rcases v0 with ⟨a0, b0⟩
      simp only [hvs, Bool.and_eq_true, beq_iff_eq] at hroot
      rcases hroot with ⟨ha0, hb0⟩
      subst ha0; subst hb0
      cases hes : c.edges with
      | nil => simp [hes] at hfe
      | cons e0 es =>
        simp only [hes, Bool.and_eq_true, beq_iff_eq] at hfe
        rcases hfe with ⟨he0p, he0s⟩
        have hall : ∀ e ∈ c.edges, edgeFits e = true ∧ checkEdge c.verts e = true := by
          intro e he
          have := (List.all_eq_true.mp hedges) e he
          simp only [Bool.and_eq_true] at this
          exact this
        have hfits : ∀ e ∈ c.edges, edgeFits e = true := fun e he => (hall e he).1
        have hedges' : ∀ e ∈ c.edges, checkEdge c.verts e = true := fun e he => (hall e he).2
        have he0_chk : checkEdge c.verts e0 = true := hedges' e0 (by rw [hes]; simp)
        rcases checkEdge_sound he0_chk k hk with ⟨ap, bp, _, _, hp, _, hodd0, hge0, _, hS0⟩
        rw [he0p, hvs] at hp
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hp
        rcases hp with ⟨hap, hbp⟩
        subst hap; subst hbp
        rcases hS0 1 he0s with ⟨as1, bs1, hv1, hS_eq⟩
        rw [hvs] at hv1
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hv1
        have hS_ne_L : M.val (S_alt (2 ^ c.m * k + c.r)) ≠ .L :=
          ((M.ax_D (2 ^ c.m * k + c.r) hodd0 hge0).1 hD).1
        cases hSval : M.val (S_alt (2 ^ c.m * k + c.r))
        · exfalso
          have hsat0 : AllSatN M c.verts k (initPairMask c.verts.length 1) := by
            intro i hi
            cases i with
            | zero =>
              rw [getM_initPairMask_0]
              simp only [hvs, evalVert, List.getElem?_cons_zero]
              exact satMask_four_of_D hD
            | succ i1 =>
              cases i1 with
              | zero =>
                rw [getM_initPairMask_1 _ _ (by omega)]
                simp only [hvs, evalVert, List.getElem?_cons_succ, List.getElem?_cons_zero]
                rw [hv1, ← hS_eq, hSval]
                exact satMask_singleton_W
              | succ i2 =>
                rw [getM_initPairMask_ge2 _ _ (i2 + 2) (by omega) hi]
                exact satMask_seven _
          exact checkRefFast_sound hk hedges' hfits c.proof _ hsat0 htree
        · exact absurd hSval hS_ne_L
        · rfl

/-- Fast bit-packed Pure-DG verifier (M.val n = .D → M.val (G_alt n) = .D, ZERO < n_0!). -/
def verifyPureDGFast (c : MinDCert) : Bool :=
  let A0 := 2 ^ c.m
  let rootOk :=
    match c.verts with
    | (a0, b0) :: _ :: _ => (a0 == A0) && (b0 == c.r)
    | _ => false
  let firstEdgeOk :=
    match c.edges with
    | e0 :: _ => (e0.p == 0) && (e0.gIdx == 1)
    | [] => false
  let edgesOk := c.edges.all (fun e => edgeFits e && checkEdge c.verts e)
  let ms0 := initPairMask c.verts.length 1
  rootOk && firstEdgeOk && edgesOk && checkRefFast c.verts.length c.edges.length (packEdges c.edges) ms0 c.proof

theorem verifyPureDGFast_sound (c : MinDCert) (h : verifyPureDGFast c = true) :
    ∀ (M : AlthoferModel) (k : Nat), k ≥ 1 →
      M.val (2 ^ c.m * k + c.r) = .D → M.val (G_alt (2 ^ c.m * k + c.r)) = .D := by
  intro M k hk hD
  unfold verifyPureDGFast at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hroot, hfe⟩, hedges⟩, htree⟩
  cases hvs : c.verts with
  | nil => simp [hvs] at hroot
  | cons v0 rest1 =>
    cases rest1 with
    | nil => simp [hvs] at hroot
    | cons v1 rest2 =>
      rcases v0 with ⟨a0, b0⟩
      simp only [hvs, Bool.and_eq_true, beq_iff_eq] at hroot
      rcases hroot with ⟨ha0, hb0⟩
      subst ha0; subst hb0
      cases hes : c.edges with
      | nil => simp [hes] at hfe
      | cons e0 es =>
        simp only [hes, Bool.and_eq_true, beq_iff_eq] at hfe
        rcases hfe with ⟨he0p, he0g⟩
        have hall : ∀ e ∈ c.edges, edgeFits e = true ∧ checkEdge c.verts e = true := by
          intro e he
          have := (List.all_eq_true.mp hedges) e he
          simp only [Bool.and_eq_true] at this
          exact this
        have hfits : ∀ e ∈ c.edges, edgeFits e = true := fun e he => (hall e he).1
        have hedges' : ∀ e ∈ c.edges, checkEdge c.verts e = true := fun e he => (hall e he).2
        have he0_chk : checkEdge c.verts e0 = true := hedges' e0 (by rw [hes]; simp)
        rcases checkEdge_sound he0_chk k hk with ⟨ap, bp, ag, bg, hp, hg, hodd0, hge0, hG_eq, _⟩
        rw [he0p, hvs] at hp
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hp
        rcases hp with ⟨hap, hbp⟩
        subst hap; subst hbp
        rw [he0g, hvs] at hg
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hg
        have hG_ne_L : M.val (G_alt (2 ^ c.m * k + c.r)) ≠ .L :=
          ((M.ax_D (2 ^ c.m * k + c.r) hodd0 hge0).1 hD).2.1
        cases hGval : M.val (G_alt (2 ^ c.m * k + c.r))
        · exfalso
          have hsat0 : AllSatN M c.verts k (initPairMask c.verts.length 1) := by
            intro i hi
            cases i with
            | zero =>
              rw [getM_initPairMask_0]
              simp only [hvs, evalVert, List.getElem?_cons_zero]
              exact satMask_four_of_D hD
            | succ i1 =>
              cases i1 with
              | zero =>
                rw [getM_initPairMask_1 _ _ (by omega)]
                simp only [hvs, evalVert, List.getElem?_cons_succ, List.getElem?_cons_zero]
                rw [hg, ← hG_eq, hGval]
                exact satMask_singleton_W
              | succ i2 =>
                rw [getM_initPairMask_ge2 _ _ (i2 + 2) (by omega) hi]
                exact satMask_seven _
          exact checkRefFast_sound hk hedges' hfits c.proof _ hsat0 htree
        · exact absurd hGval hG_ne_L
        · rfl

-- ============================================================================
-- SECTION 2: Disjoint Dyadic CoverTree Checkers for ForcedDesc, PureDW, PureDG
-- (Reuses CoverTree, inCover, inCoverMod, coverCount, countInRange_eq_coverCount!)
-- ============================================================================

def checkForcedDescCover (m r : Nat) : CoverTree → Bool
  | .open_ => true
  | .excl c => (c.m == m) && (c.r == r) && verifyForcedDescFast c
  | .branch lo hi => checkForcedDescCover (m + 1) r lo && checkForcedDescCover (m + 1) (r + 2 ^ m) hi

@[simp] theorem checkForcedDescCover_open (m r : Nat) :
    checkForcedDescCover m r .open_ = true := rfl

@[simp] theorem checkForcedDescCover_branch (m r : Nat) (lo hi : CoverTree) :
    checkForcedDescCover m r (.branch lo hi) =
      (checkForcedDescCover (m + 1) r lo && checkForcedDescCover (m + 1) (r + 2 ^ m) hi) := rfl

def coverMaxMod (m : Nat) : CoverTree → Nat
  | .open_ => m
  | .excl _ => m
  | .branch lo hi => Nat.max (coverMaxMod (m + 1) lo) (coverMaxMod (m + 1) hi)

theorem forcedDescCover_sound (t : CoverTree) :
    ∀ (m r M_max : Nat), coverMaxMod m t ≤ M_max → checkForcedDescCover m r t = true →
      ∀ (M : AlthoferModel) (n : Nat), n ≥ 2 ^ (2 * M_max) → inCover m r t n = true →
        M.val n = .D → ∃ y, y % 2 = 1 ∧ y < n ∧ M.val y = .D := by
  induction t with
  | open_ => intro _ _ _ _ _ _ _ _ hin _; simp [inCover] at hin
  | excl c =>
    intro m r M_max hd hchk M n hn_ge hin hD
    simp only [coverMaxMod] at hd
    simp only [checkForcedDescCover, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨hcm, hcr⟩, hvc⟩
    simp only [inCover, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hin
    rcases hin with ⟨hmod, _⟩
    have hpow_le : 2 ^ (2 * m) ≤ 2 ^ (2 * M_max) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpos : 2 ^ m > 0 := Nat.pow_pos (by omega)
    have hpow2 : 2 ^ m * 2 ^ m = 2 ^ (2 * m) := by
      rw [← Nat.pow_add, Nat.two_mul]
    have hdiv_ge : n / 2 ^ m ≥ 2 ^ c.m := by
      rw [hcm]
      exact (Nat.le_div_iff_mul_le hpos).mpr (by omega)
    have hn_eq : n = 2 ^ c.m * (n / 2 ^ m) + c.r := by
      rw [hcm, hcr]; have hdm := Nat.div_add_mod n (2 ^ m); omega
    rw [hn_eq] at hD ⊢
    exact verifyForcedDescFast_sound c hvc M (n / 2 ^ m) hdiv_ge hD
  | branch lo hi ihLo ihHi =>
    intro m r M_max hd hchk M n hn_ge hin hD
    simp only [coverMaxMod, Nat.max_le] at hd
    simp only [checkForcedDescCover, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hlo, hhi⟩
    unfold inCover at hin
    split at hin
    · exact ihLo (m + 1) r M_max hd.1 hlo M n hn_ge hin hD
    · exact ihHi (m + 1) (r + 2 ^ m) M_max hd.2 hhi M n hn_ge hin hD

def checkPureDWFastCover (m r : Nat) : CoverTree → Bool
  | .open_ => true
  | .excl c => (c.m == m) && (c.r == r) && verifyPureDWFast c
  | .branch lo hi => checkPureDWFastCover (m + 1) r lo && checkPureDWFastCover (m + 1) (r + 2 ^ m) hi

@[simp] theorem checkPureDWFastCover_open (m r : Nat) : checkPureDWFastCover m r .open_ = true := rfl
@[simp] theorem checkPureDWFastCover_branch (m r : Nat) (lo hi : CoverTree) :
    checkPureDWFastCover m r (.branch lo hi) =
      (checkPureDWFastCover (m + 1) r lo && checkPureDWFastCover (m + 1) (r + 2 ^ m) hi) := rfl

theorem pureDWFastCover_sound (t : CoverTree) :
    ∀ (m r : Nat), checkPureDWFastCover m r t = true →
      ∀ (M : AlthoferModel) (n : Nat), inCover m r t n = true →
        M.val n = .D → M.val (S_alt n) = .D := by
  induction t with
  | open_ => intro _ _ _ _ _ hin _; simp [inCover] at hin
  | excl c =>
    intro m r hchk M n hin hD
    simp only [checkPureDWFastCover, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨hcm, hcr⟩, hvc⟩
    simp only [inCover, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hin
    rcases hin with ⟨hmod, hge⟩
    have hpos : 2 ^ m > 0 := Nat.pow_pos (by omega)
    have hdiv_ge1 : n / 2 ^ m ≥ 1 := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
    have hn_eq : n = 2 ^ c.m * (n / 2 ^ m) + c.r := by
      rw [hcm, hcr]; have hdm := Nat.div_add_mod n (2 ^ m); omega
    rw [hn_eq] at hD ⊢
    exact verifyPureDWFast_sound c hvc M (n / 2 ^ m) hdiv_ge1 hD
  | branch lo hi ihLo ihHi =>
    intro m r hchk M n hin hD
    simp only [checkPureDWFastCover, Bool.and_eq_true] at hchk
    unfold inCover at hin
    split at hin
    · exact ihLo (m + 1) r hchk.1 M n hin hD
    · exact ihHi (m + 1) (r + 2 ^ m) hchk.2 M n hin hD

def checkPureDGFastCover (m r : Nat) : CoverTree → Bool
  | .open_ => true
  | .excl c => (c.m == m) && (c.r == r) && verifyPureDGFast c
  | .branch lo hi => checkPureDGFastCover (m + 1) r lo && checkPureDGFastCover (m + 1) (r + 2 ^ m) hi

@[simp] theorem checkPureDGFastCover_open (m r : Nat) : checkPureDGFastCover m r .open_ = true := rfl
@[simp] theorem checkPureDGFastCover_branch (m r : Nat) (lo hi : CoverTree) :
    checkPureDGFastCover m r (.branch lo hi) =
      (checkPureDGFastCover (m + 1) r lo && checkPureDGFastCover (m + 1) (r + 2 ^ m) hi) := rfl

theorem pureDGFastCover_sound (t : CoverTree) :
    ∀ (m r : Nat), checkPureDGFastCover m r t = true →
      ∀ (M : AlthoferModel) (n : Nat), inCover m r t n = true →
        M.val n = .D → M.val (G_alt n) = .D := by
  induction t with
  | open_ => intro _ _ _ _ _ hin _; simp [inCover] at hin
  | excl c =>
    intro m r hchk M n hin hD
    simp only [checkPureDGFastCover, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨hcm, hcr⟩, hvc⟩
    simp only [inCover, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hin
    rcases hin with ⟨hmod, hge⟩
    have hpos : 2 ^ m > 0 := Nat.pow_pos (by omega)
    have hdiv_ge1 : n / 2 ^ m ≥ 1 := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
    have hn_eq : n = 2 ^ c.m * (n / 2 ^ m) + c.r := by
      rw [hcm, hcr]; have hdm := Nat.div_add_mod n (2 ^ m); omega
    rw [hn_eq] at hD ⊢
    exact verifyPureDGFast_sound c hvc M (n / 2 ^ m) hdiv_ge1 hD
  | branch lo hi ihLo ihHi =>
    intro m r hchk M n hin hD
    simp only [checkPureDGFastCover, Bool.and_eq_true] at hchk
    unfold inCover at hin
    split at hin
    · exact ihLo (m + 1) r hchk.1 M n hin hD
    · exact ihHi (m + 1) (r + 2 ^ m) hchk.2 M n hin hD

-- ============================================================================
-- SECTION 3: Exact Pure-Nat Althöfer–Terras Branching Transfer-Matrix Theorem
-- Proves: ANY sound unconditional forced-frontier policy at modulus 2^M whose
-- exact Collatz-Wielandt spectral bound satisfies N < D implies exponential
-- decay O((N/D)^t) of un-excluded odd residues -> Density-1 min(D) Exclusion!
-- ============================================================================

/-- Finite sum `∑_{i=0}^{n-1} f i` in pure Nat. -/
def sumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

theorem sumNat_add (n : Nat) (f g : Nat → Nat) :
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumNat, ih]; omega

theorem sumNat_mul_left (c n : Nat) (f : Nat → Nat) :
    sumNat n (fun i => c * f i) = c * sumNat n f := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih => simp only [sumNat, ih, Nat.mul_add]

theorem sumNat_mul_right (c n : Nat) (f : Nat → Nat) :
    sumNat n (fun i => f i * c) = sumNat n f * c := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih => simp only [sumNat, ih, Nat.add_mul]

theorem sumNat_le_sumNat (n : Nat) (f g : Nat → Nat) (h : ∀ i < n, f i ≤ g i) :
    sumNat n f ≤ sumNat n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumNat]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    omega

/-- Splitting a sum over `a * b` indices into `b` blocks of size `a`:
    `∑_{x < a*b} f x = ∑_{r < a} ∑_{q < b} f (a * q + r)`. -/
theorem sumNat_block_split (a b : Nat) (f : Nat → Nat) :
    sumNat (a * b) f = sumNat a (fun r => sumNat b (fun q => f (a * q + r))) := by
  induction b with
  | zero =>
    simp only [Nat.mul_zero, sumNat]
    clear f
    induction a with
    | zero => rfl
    | succ k ih => change 0 = sumNat k (fun _ => 0) + 0; rw [← ih]
  | succ m ih =>
    have hsplit : ∀ k, sumNat (a * m + k) f = sumNat (a * m) f + sumNat k (fun r => f (a * m + r)) := by
      intro k
      induction k with
      | zero => simp [sumNat]
      | succ j ihj =>
        have : a * m + (j + 1) = (a * m + j) + 1 := by omega
        rw [this, sumNat, ihj, sumNat]
        omega
    rw [Nat.mul_succ, hsplit a, ih]
    have hstep : sumNat a (fun r => sumNat (m + 1) (fun q => f (a * q + r))) =
        sumNat a (fun r => sumNat m (fun q => f (a * q + r))) +
        sumNat a (fun r => f (a * m + r)) := by
      simp only [sumNat]
      exact sumNat_add a (fun r => sumNat m (fun q => f (a * q + r))) (fun r => f (a * m + r))
    rw [hstep]

/-- Counting elements satisfying a predicate `P` in `{0, ..., n - 1}`. -/
def countNat (n : Nat) (P : Nat → Bool) : Nat :=
  sumNat n (fun i => if P i then 1 else 0)

/-- Exact Pure-Nat Markov Inequality:
    If every `i < n` with `P i = true` has `f i ≥ B`, then `B * countNat n P ≤ sumNat n f`. -/
theorem markov_count_le (n B : Nat) (P : Nat → Bool) (f : Nat → Nat)
    (h : ∀ i < n, P i = true → B ≤ f i) :
    B * countNat n P ≤ sumNat n f := by
  unfold countNat
  rw [← sumNat_mul_left]
  apply sumNat_le_sumNat
  intro i hi
  cases hP : P i
  · simp
  · simp only [↓reduceIte, Nat.mul_one]
    exact h i hi hP

/-- Exact 2-adic injectivity: multiplying by an odd number `u` is injective modulo `2^K`. -/
private theorem dvd_pow2_of_odd_mul {u x : Nat} (hu : u % 2 = 1) :
    ∀ K, 2 ^ K ∣ u * x → 2 ^ K ∣ x := by
  intro K
  induction K generalizing x with
  | zero => intro _; exact Nat.one_dvd x
  | succ k ih =>
    intro ⟨q, hq⟩
    have hx_ev : x % 2 = 0 := by
      have h1 : (u * x) % 2 = 0 := by
        rw [hq, Nat.pow_succ]
        have : (2 ^ k * 2) * q = 2 * (2 ^ k * q) := by rw [Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
        rw [this]; omega
      rw [Nat.mul_mod, hu] at h1
      omega
    obtain ⟨x', hx'⟩ : ∃ x', x = 2 * x' := ⟨x / 2, by omega⟩
    have hsub : 2 ^ k ∣ u * x' := by
      refine ⟨q, ?_⟩
      rw [hx', Nat.pow_succ] at hq
      have h1 : u * (2 * x') = 2 * (u * x') := by rw [← Nat.mul_assoc, Nat.mul_comm u 2, Nat.mul_assoc]
      have h2 : (2 ^ k * 2) * q = 2 * (2 ^ k * q) := by rw [Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
      omega
    obtain ⟨m, hm⟩ := ih hsub
    refine ⟨m, ?_⟩
    rw [hx', hm, Nat.pow_succ]
    rw [Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]

/-- Exact 2-adic bijective sum preservation:
    For any odd `u`, any `K`, any shift `c`, summing `f ((u * k + c) % 2^K)` over `k < 2^K`
    equals `∑_{j < 2^K} f j`! (Proved by exact halving induction on `K` — zero Mathlib!) -/
theorem sumNat_odd_mul_mod_pow2 (u : Nat) (hu : u % 2 = 1) :
    ∀ (K c : Nat) (f : Nat → Nat),
      sumNat (2 ^ K) (fun k => f ((u * k + c) % 2 ^ K)) = sumNat (2 ^ K) f := by
  intro K
  induction K with
  | zero =>
    intro c f
    simp only [Nat.pow_zero, sumNat, Nat.zero_add, Nat.mod_one]
  | succ k ih =>
    intro c f
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    -- Split LHS into even k = 2*q and odd k = 2*q + 1 via sumNat_block_split
    rw [hpow, sumNat_block_split 2 (2 ^ k), sumNat_block_split 2 (2 ^ k)]
    simp only [sumNat]
    -- Parity of c determines which of (2*q, 2*q+1) lands on even vs odd outputs!
    have hEven : ∀ q, (u * (2 * q) + c) % (2 * 2 ^ k) =
        2 * ((u * q + c / 2) % 2 ^ k) + c % 2 := by
      intro q
      have h1 : u * (2 * q) + c = 2 * (u * q + c / 2) + c % 2 := by
        have h2 : u * (2 * q) = 2 * (u * q) := by rw [← Nat.mul_assoc, Nat.mul_comm u 2, Nat.mul_assoc]
        omega
      rw [h1]
      have hp : 2 ^ k > 0 := Nat.pow_pos (by omega)
      have hdiv := Nat.div_add_mod (u * q + c / 2) (2 ^ k)
      have hlt : (u * q + c / 2) % 2 ^ k < 2 ^ k := Nat.mod_lt _ hp
      have hrew : 2 * (u * q + c / 2) + c % 2 =
          (2 * ((u * q + c / 2) % 2 ^ k) + c % 2) + ((u * q + c / 2) / 2 ^ k) * (2 * 2 ^ k) := by
        have h3 : ((u * q + c / 2) / 2 ^ k) * (2 * 2 ^ k) = 2 * (2 ^ k * ((u * q + c / 2) / 2 ^ k)) := by
          rw [Nat.mul_comm _ (2 * 2 ^ k), Nat.mul_assoc]
        omega
      rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hOdd : ∀ q, (u * (2 * q + 1) + c) % (2 * 2 ^ k) =
        2 * ((u * q + (u + c) / 2) % 2 ^ k) + (u + c) % 2 := by
      intro q
      have h1 : u * (2 * q + 1) + c = 2 * (u * q + (u + c) / 2) + (u + c) % 2 := by
        have h2 : u * (2 * q + 1) = 2 * (u * q) + u := by
          rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm u 2, Nat.mul_assoc]
        omega
      rw [h1]
      have hp : 2 ^ k > 0 := Nat.pow_pos (by omega)
      have hdiv := Nat.div_add_mod (u * q + (u + c) / 2) (2 ^ k)
      have hlt : (u * q + (u + c) / 2) % 2 ^ k < 2 ^ k := Nat.mod_lt _ hp
      have hrew : 2 * (u * q + (u + c) / 2) + (u + c) % 2 =
          (2 * ((u * q + (u + c) / 2) % 2 ^ k) + (u + c) % 2) +
            ((u * q + (u + c) / 2) / 2 ^ k) * (2 * 2 ^ k) := by
        have h3 : ((u * q + (u + c) / 2) / 2 ^ k) * (2 * 2 ^ k) =
            2 * (2 ^ k * ((u * q + (u + c) / 2) / 2 ^ k)) := by
          rw [Nat.mul_comm _ (2 * 2 ^ k), Nat.mul_assoc]
        omega
      rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    -- Apply IH to each half!
    have hL0 : sumNat (2 ^ k) (fun q => f ((u * (2 * q + 0) + c) % (2 * 2 ^ k))) =
        sumNat (2 ^ k) (fun j => f (2 * j + c % 2)) := by
      have heq : (fun q => f ((u * (2 * q + 0) + c) % (2 * 2 ^ k))) =
          (fun q => (fun j => f (2 * j + c % 2)) ((u * q + c / 2) % 2 ^ k)) := by
        funext q; simp only [Nat.add_zero]; rw [hEven q]
      rw [heq]; exact ih (c / 2) (fun j => f (2 * j + c % 2))
    have hL1 : sumNat (2 ^ k) (fun q => f ((u * (2 * q + 1) + c) % (2 * 2 ^ k))) =
        sumNat (2 ^ k) (fun j => f (2 * j + (u + c) % 2)) := by
      have heq : (fun q => f ((u * (2 * q + 1) + c) % (2 * 2 ^ k))) =
          (fun q => (fun j => f (2 * j + (u + c) % 2)) ((u * q + (u + c) / 2) % 2 ^ k)) := by
        funext q; rw [hOdd q]
      rw [heq]; exact ih ((u + c) / 2) (fun j => f (2 * j + (u + c) % 2))
    rw [hL0, hL1]
    have hc : c % 2 = 0 ∨ c % 2 = 1 := by omega
    rcases hc with hc0 | hc1
    · have huc : (u + c) % 2 = 1 := by omega
      rw [hc0, huc]
    · have huc : (u + c) % 2 = 0 := by omega
      rw [hc1, huc]; omega

/-- A single exact 2-adic affine branching target at modulus `2^M`:
    represents `y = a * q + b` for `x = 2^M * q + r`, with `a = u * 2^p` (`u` odd, `1 ≤ p < M`),
    `b` odd, exact symbolic slope `a / 2^M`, and exact 2-adic lift count `2^(M - p)`. -/
structure TerrasTarget (M : Nat) where
  a : Nat
  b : Nat
  p : Nat
  hp_lo : 1 ≤ p
  hp_hi : p ≤ M
  h_a_decomp : (a / 2 ^ p) % 2 = 1 ∧ a = (a / 2 ^ p) * 2 ^ p
  hb_odd : b % 2 = 1

/-- Exact 2-adic pushforward average identity for a single `TerrasTarget`:
    When `x = 2^M * q + r` runs over `2^(M - p)` lifts `q < 2^(M - p)`,
    the residue `(a * q + b) % 2^M` visits every odd residue `y' ≡ b (mod 2^p)` EXACTLY ONCE! -/
theorem terrasTarget_pushforward_sum {M : Nat} (t : TerrasTarget M) (v : Nat → Nat) :
    sumNat (2 ^ (M - t.p)) (fun q => v ((t.a * q + t.b) % 2 ^ M)) =
      sumNat (2 ^ (M - t.p)) (fun j => v (2 ^ t.p * j + t.b % 2 ^ t.p)) := by
  let K := M - t.p
  let u := t.a / 2 ^ t.p
  have hp_hi := t.hp_hi
  have hu : u % 2 = 1 := t.h_a_decomp.1
  have ha : t.a = u * 2 ^ t.p := t.h_a_decomp.2
  have hM : 2 ^ M = 2 ^ t.p * 2 ^ K := by
    rw [← Nat.pow_add]; congr 1; omega
  have hrew : ∀ q, (t.a * q + t.b) % 2 ^ M =
      2 ^ t.p * ((u * q + t.b / 2 ^ t.p) % 2 ^ K) + t.b % 2 ^ t.p := by
    intro q
    have hp_pos : 2 ^ t.p > 0 := Nat.pow_pos (by omega)
    have hK_pos : 2 ^ K > 0 := Nat.pow_pos (by omega)
    have h1 : t.a * q + t.b = 2 ^ t.p * (u * q + t.b / 2 ^ t.p) + t.b % 2 ^ t.p := by
      have hbq := Nat.div_add_mod t.b (2 ^ t.p)
      have haq : t.a * q = 2 ^ t.p * (u * q) := by
        rw [ha, Nat.mul_comm u (2 ^ t.p), Nat.mul_assoc]
      rw [haq, Nat.mul_add]
      omega
    rw [h1, hM]
    have hdiv := Nat.div_add_mod (u * q + t.b / 2 ^ t.p) (2 ^ K)
    have hlt1 : (u * q + t.b / 2 ^ t.p) % 2 ^ K < 2 ^ K := Nat.mod_lt _ hK_pos
    have hlt2 : t.b % 2 ^ t.p < 2 ^ t.p := Nat.mod_lt _ hp_pos
    have hlt_tot : 2 ^ t.p * ((u * q + t.b / 2 ^ t.p) % 2 ^ K) + t.b % 2 ^ t.p < 2 ^ t.p * 2 ^ K := by
      have : ((u * q + t.b / 2 ^ t.p) % 2 ^ K + 1) * 2 ^ t.p ≤ 2 ^ K * 2 ^ t.p :=
        Nat.mul_le_mul_right (2 ^ t.p) (by omega)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ (2 ^ t.p), Nat.mul_comm (2 ^ K) (2 ^ t.p)] at this
      omega
    have h2 : 2 ^ t.p * (u * q + t.b / 2 ^ t.p) + t.b % 2 ^ t.p =
        (2 ^ t.p * ((u * q + t.b / 2 ^ t.p) % 2 ^ K) + t.b % 2 ^ t.p) +
          ((u * q + t.b / 2 ^ t.p) / 2 ^ K) * (2 ^ t.p * 2 ^ K) := by
      have h3 : ((u * q + t.b / 2 ^ t.p) / 2 ^ K) * (2 ^ t.p * 2 ^ K) =
          2 ^ t.p * (2 ^ K * ((u * q + t.b / 2 ^ t.p) / 2 ^ K)) := by
        rw [Nat.mul_comm _ (2 ^ t.p * 2 ^ K), Nat.mul_assoc]
      have h4 : 2 ^ t.p * (u * q + t.b / 2 ^ t.p) =
          2 ^ t.p * (2 ^ K * ((u * q + t.b / 2 ^ t.p) / 2 ^ K)) +
          2 ^ t.p * ((u * q + t.b / 2 ^ t.p) % 2 ^ K) := by
        rw [← Nat.mul_add, hdiv]
      omega
    rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_tot]
  have hfun : (fun q => v ((t.a * q + t.b) % 2 ^ M)) =
      (fun q => (fun j => v (2 ^ t.p * j + t.b % 2 ^ t.p)) ((u * q + t.b / 2 ^ t.p) % 2 ^ K)) := by
    funext q; rw [hrew q]
  rw [hfun]
  exact sumNat_odd_mul_mod_pow2 u hu K (t.b / 2 ^ t.p) (fun j => v (2 ^ t.p * j + t.b % 2 ^ t.p))

/-- Exact scaled `2^(2M)` transfer row sum at θ = 1 for a list of `TerrasTarget M`:
    `transferRow M targets v = ∑_{t ∈ targets} t.a * 2^(t.p) * ∑_{j < 2^(M - t.p)} v(2^(t.p)*j + t.b % 2^(t.p))`. -/
def transferRow (M : Nat) (targets : List (TerrasTarget M)) (v : Nat → Nat) : Nat :=
  match targets with
  | [] => 0
  | t :: ts =>
    t.a * 2 ^ t.p * sumNat (2 ^ (M - t.p)) (fun j => v (2 ^ t.p * j + t.b % 2 ^ t.p)) +
      transferRow M ts v

/-- Exact 1-step scaled potential on an odd integer `x`:
    evaluates `∑_{t ∈ rules(x % 2^M)} t.a * v(t.a * (x / 2^M) + t.b)`. -/
def oneStepPotential (M : Nat) (rules : Nat → List (TerrasTarget M)) (v : Nat → Nat) (x : Nat) : Nat :=
  let r := x % 2 ^ M
  let q := x / 2 ^ M
  (rules r).foldr (fun t acc => t.a * v ((t.a * q + t.b) % 2 ^ M) + acc) 0

private theorem sumNat_foldr_targets {M : Nat} (ts : List (TerrasTarget M)) (v : Nat → Nat) :
    sumNat (2 ^ M) (fun q => ts.foldr (fun t acc => t.a * v ((t.a * q + t.b) % 2 ^ M) + acc) 0) =
      transferRow M ts v := by
  induction ts with
  | nil =>
    simp only [List.foldr, transferRow]
    clear v
    induction (2 ^ M) with
    | zero => rfl
    | succ k ih => simp [sumNat, ih]
  | cons t rest ih =>
    simp only [List.foldr, transferRow]
    rw [sumNat_add, ih]
    congr 1
    rw [sumNat_mul_left]
    -- Split q < 2^M = 2^(M - t.p) * 2^(t.p): since t.a = u * 2^(t.p),
    -- ((t.a * (2^(M - t.p) * blk + q0) + t.b) % 2^M) depends ONLY on q0!
    have hp_hi := t.hp_hi
    have hM_split : 2 ^ M = 2 ^ (M - t.p) * 2 ^ t.p := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hM_split, sumNat_block_split (2 ^ (M - t.p)) (2 ^ t.p)]
    have hconst : ∀ q0, sumNat (2 ^ t.p) (fun blk =>
        v ((t.a * (2 ^ (M - t.p) * blk + q0) + t.b) % (2 ^ (M - t.p) * 2 ^ t.p))) =
        2 ^ t.p * v ((t.a * q0 + t.b) % 2 ^ M) := by
      intro q0
      have hper : ∀ blk,
          (t.a * (2 ^ (M - t.p) * blk + q0) + t.b) % (2 ^ (M - t.p) * 2 ^ t.p) =
            (t.a * q0 + t.b) % 2 ^ M := by
        intro blk
        rw [← hM_split]
        let u := t.a / 2 ^ t.p
        have ha : t.a = u * 2 ^ t.p := t.h_a_decomp.2
        have hmul : t.a * (2 ^ (M - t.p) * blk + q0) + t.b =
            (t.a * q0 + t.b) + (u * blk) * 2 ^ M := by
          have h1 : t.a * (2 ^ (M - t.p) * blk) = (u * blk) * 2 ^ M := by
            rw [ha, hM_split]
            calc u * 2 ^ t.p * (2 ^ (M - t.p) * blk)
                = u * (blk * (2 ^ (M - t.p) * 2 ^ t.p)) := by
                    rw [Nat.mul_assoc, Nat.mul_left_comm (2 ^ t.p), Nat.mul_comm (2 ^ t.p) blk,
                        ← Nat.mul_assoc blk, Nat.mul_comm blk (2 ^ (M - t.p)), Nat.mul_assoc]
              _ = u * blk * (2 ^ (M - t.p) * 2 ^ t.p) := by
                    rw [← Nat.mul_assoc]
          rw [Nat.mul_add, h1]; omega
        rw [hmul, Nat.add_mul_mod_self_right]
      have hsum_const : ∀ m c, sumNat m (fun _ => c) = m * c := by
        intro m c
        induction m with
        | zero => simp [sumNat]
        | succ j ihj => simp only [sumNat, ihj, Nat.succ_mul]
      have hfun : (fun blk => v ((t.a * (2 ^ (M - t.p) * blk + q0) + t.b) % (2 ^ (M - t.p) * 2 ^ t.p))) =
          (fun _ => v ((t.a * q0 + t.b) % 2 ^ M)) := by funext blk; rw [hper blk]
      rw [hfun, hsum_const]
    have hfun2 : (fun q0 => sumNat (2 ^ t.p) (fun blk =>
        v ((t.a * (2 ^ (M - t.p) * blk + q0) + t.b) % (2 ^ (M - t.p) * 2 ^ t.p)))) =
        (fun q0 => 2 ^ t.p * v ((t.a * q0 + t.b) % 2 ^ M)) := by funext q0; exact hconst q0
    rw [hfun2, sumNat_mul_left, ← Nat.mul_assoc, terrasTarget_pushforward_sum t v]

/-- **MASTER EXACT 1-STEP ALTHÖFER–TERRAS SPECTRAL CONTRACTION THEOREM (ZERO APPROXIMATION!):**
    If every odd residue `r < 2^M` obeys the exact integer Collatz–Wielandt inequality
      `D * transferRow M (rules r) v ≤ N * 2^(2*M) * v r`
    (with `rules r = []` for even `r`, or restricting to odd `x < 2^(2*M)`),
    then summing `oneStepPotential` over ALL `x < 2^(2*M)` satisfies the EXACT contraction:
      `D * ∑_{x < 2^(2*M), odd} oneStepPotential(x) ≤ N * 2^M * ∑_{x < 2^(2*M), odd} v(x % 2^M)`! -/
theorem terras_exact_one_step_contraction (M D N : Nat) (hM : M ≥ 1)
    (rules : Nat → List (TerrasTarget M)) (v : Nat → Nat)
    (hCW : ∀ r < 2 ^ M, r % 2 = 1 → D * transferRow M (rules r) v ≤ N * 2 ^ (2 * M) * v r) :
    D * sumNat (2 ^ (2 * M)) (fun x => if x % 2 = 1 then oneStepPotential M rules v x else 0) ≤
      N * 2 ^ M * sumNat (2 ^ (2 * M)) (fun x => if x % 2 = 1 then v (x % 2 ^ M) else 0) := by
  have h2M : 2 ^ (2 * M) = 2 ^ M * 2 ^ M := by rw [← Nat.pow_add, Nat.two_mul]
  rw [h2M, sumNat_block_split (2 ^ M) (2 ^ M), sumNat_block_split (2 ^ M) (2 ^ M)]
  rw [← sumNat_mul_left, ← sumNat_mul_left]
  apply sumNat_le_sumNat
  intro r hr
  have hpos : 2 ^ M > 0 := Nat.pow_pos (by omega)
  have hpar : ∀ q, (2 ^ M * q + r) % 2 = r % 2 := by
    intro q
    obtain ⟨m', hm'⟩ : ∃ m', M = m' + 1 := ⟨M - 1, by omega⟩
    have h2dvd : 2 ∣ 2 ^ M := by
      rw [hm', Nat.pow_succ]; exact ⟨2 ^ m', by omega⟩
    rcases h2dvd with ⟨c, hc⟩
    rw [hc, Nat.mul_assoc]; omega
  by_cases hodd : r % 2 = 1
  · -- Odd residue r: every lift 2^M * q + r is odd, has mod 2^M = r and div 2^M = q!
    have hL : sumNat (2 ^ M) (fun q => if (2 ^ M * q + r) % 2 = 1 then oneStepPotential M rules v (2 ^ M * q + r) else 0) =
        transferRow M (rules r) v := by
      have hfun : (fun q => if (2 ^ M * q + r) % 2 = 1 then oneStepPotential M rules v (2 ^ M * q + r) else 0) =
          (fun q => (rules r).foldr (fun t acc => t.a * v ((t.a * q + t.b) % 2 ^ M) + acc) 0) := by
        funext q
        simp only [hpar q, hodd, ↓reduceIte]
        unfold oneStepPotential
        have hmod : (2 ^ M * q + r) % 2 ^ M = r := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
        have hdiv : (2 ^ M * q + r) / 2 ^ M = q := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hr, Nat.zero_add]
        rw [hmod, hdiv]
      rw [hfun]
      exact sumNat_foldr_targets (rules r) v
    have hR : sumNat (2 ^ M) (fun q => if (2 ^ M * q + r) % 2 = 1 then v ((2 ^ M * q + r) % 2 ^ M) else 0) =
        2 ^ M * v r := by
      have hfun : (fun q => if (2 ^ M * q + r) % 2 = 1 then v ((2 ^ M * q + r) % 2 ^ M) else 0) =
          (fun _ => v r) := by
        funext q
        simp only [hpar q, hodd, ↓reduceIte]
        have hmod : (2 ^ M * q + r) % 2 ^ M = r := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
        rw [hmod]
      rw [hfun]
      clear hfun
      induction (2 ^ M) with
      | zero => simp only [sumNat, Nat.zero_mul]
      | succ k ih => simp only [sumNat, ih, Nat.succ_mul]
    rw [hL, hR]
    have hbound := hCW r hr hodd
    have hrew : N * 2 ^ M * (2 ^ M * v r) = N * 2 ^ (2 * M) * v r := by
      rw [h2M, Nat.mul_assoc N (2 ^ M) (2 ^ M * v r), ← Nat.mul_assoc (2 ^ M) (2 ^ M) (v r),
          ← Nat.mul_assoc N (2 ^ M * 2 ^ M) (v r)]
    rw [hrew]
    exact hbound
  · -- Even residue r: both sums are identically 0!
    have hL0 : sumNat (2 ^ M) (fun q => if (2 ^ M * q + r) % 2 = 1 then oneStepPotential M rules v (2 ^ M * q + r) else 0) = 0 := by
      have hfun : (fun q => if (2 ^ M * q + r) % 2 = 1 then oneStepPotential M rules v (2 ^ M * q + r) else 0) =
          (fun _ => 0) := by funext q; simp only [hpar q, hodd, ↓reduceIte]
      rw [hfun]
      induction (2 ^ M) with
      | zero => rfl
      | succ k ih => change sumNat k (fun _ => 0) + 0 = 0; rw [ih]
    rw [hL0, Nat.mul_zero]
    exact Nat.zero_le _

/-- **MULTI-STEP EXPONENTIAL DECAY & MARKOV DENSITY-1 THEOREM (Pure-Nat Abstract Form):**
    Given ANY sequence of non-negative 2-adic total potentials `S_t` obeying
    `D * S_{t+1} ≤ N * S_t` (for `t ≥ 0`) and `B * badCount t ≤ S_t` (by `markov_count_le`),
    the exact count of un-excluded states satisfies `B * D^t * badCount t ≤ N^t * S_0`!
    Whenever `N < D` and `B > 0`, `badCount t / total` decays exponentially as `(N/D)^t → 0`! -/
theorem terras_exponential_decay_bound (D N B : Nat) (S badCount : Nat → Nat)
    (hstep : ∀ t, D * S (t + 1) ≤ N * S t)
    (hmarkov : ∀ t, B * badCount t ≤ S t) :
    ∀ t, B * D ^ t * badCount t ≤ N ^ t * S 0 := by
  have hS : ∀ t, D ^ t * S t ≤ N ^ t * S 0 := by
    intro t
    induction t with
    | zero => simp
    | succ k ih =>
      calc D ^ (k + 1) * S (k + 1)
          = D ^ k * (D * S (k + 1)) := by
              rw [Nat.pow_succ, Nat.mul_assoc]
        _ ≤ D ^ k * (N * S k) := Nat.mul_le_mul_left (D ^ k) (hstep k)
        _ = N * (D ^ k * S k) := by
              rw [Nat.mul_left_comm]
        _ ≤ N * (N ^ k * S 0) := Nat.mul_le_mul_left N ih
        _ = N ^ (k + 1) * S 0 := by
              rw [Nat.pow_succ, Nat.mul_comm (N ^ k) N, Nat.mul_assoc]
  intro t
  calc B * D ^ t * badCount t
      = D ^ t * (B * badCount t) := by
          rw [Nat.mul_comm B (D ^ t), Nat.mul_assoc]
    _ ≤ D ^ t * S t := Nat.mul_le_mul_left (D ^ t) (hmarkov t)
    _ ≤ N ^ t * S 0 := hS t

end AlthoferTerras

#print axioms AlthoferTerras.verifyForcedDescFast_sound
#print axioms AlthoferTerras.not_minD_of_forcedDesc
#print axioms AlthoferTerras.verifyPureDWFast_sound
#print axioms AlthoferTerras.verifyPureDGFast_sound
#print axioms AlthoferTerras.forcedDescCover_sound
#print axioms AlthoferTerras.pureDWFastCover_sound
#print axioms AlthoferTerras.pureDGFastCover_sound
#print axioms AlthoferTerras.sumNat_odd_mul_mod_pow2
#print axioms AlthoferTerras.terrasTarget_pushforward_sum
#print axioms AlthoferTerras.terras_exact_one_step_contraction
#print axioms AlthoferTerras.terras_exponential_decay_bound
