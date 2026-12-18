/-
  AlthoferBackward.lean —
    1. Exact Backward G^{-1}(n) Forced L-Wave Theorem (`G_inv_exists`, `minD_forces_S_Ginv_L`)
    2. Formal 3-Diamond Escalator Inductive Reduction of the Althöfer Prize (`escalator_pureDW_reduction`,
       `pureDW_non_escalator_implies_no_draws`): reduces D = ∅ globally to Pure-DW on non-escalator residues!
    3. Exact (2, 3)-Adic Bit-Packed Verifier & Counting Theorem (`verifyCertFast3_sound`,
       `coverTree3_sound`, `countInRange3_eq_coverCount`) for progressions 3 * 2^m * k + r!

  Zero external dependencies beyond AlthoferFastChecker.lean (pure Lean 4.36.0 Init).
  Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

import AlthoferFastChecker

namespace AlthoferBackward

open AlthoferGame AlthoferCert AlthoferFast

-- ============================================================================
-- SECTION 1: Exact Backward G^{-1}(n) Existence & Forced L-Wave for min(D)
-- ============================================================================

/-- Every odd integer n ≥ 5 not divisible by 3 has a unique odd G-predecessor p < n (p ≥ 3). -/
theorem G_inv_exists {n : Nat} (hodd : n % 2 = 1) (hge : n ≥ 5) (hndiv3 : n % 3 ≠ 0) :
    ∃ p : Nat, p % 2 = 1 ∧ p ≥ 3 ∧ p < n ∧ G_alt p = n := by
  have h12 : n % 12 = 1 ∨ n % 12 = 5 ∨ n % 12 = 7 ∨ n % 12 = 11 := by omega
  rcases h12 with h | h | h | h
  · refine ⟨(2 * n + 1) / 3, by omega, by omega, by omega, ?_⟩
    rw [eval_G_1 (by omega)]; omega
  · refine ⟨(2 * n - 1) / 3, by omega, by omega, by omega, ?_⟩
    rw [eval_G_3 (by omega)]; omega
  · refine ⟨(2 * n + 1) / 3, by omega, by omega, by omega, ?_⟩
    rw [eval_G_1 (by omega)]; omega
  · refine ⟨(2 * n - 1) / 3, by omega, by omega, by omega, ?_⟩
    rw [eval_G_3 (by omega)]; omega

/-- Master Backward min(D) Theorem:
    Whenever n = min(D) has n ≥ 5 and 3 ∤ n (2/3 of all odd integers, including ALL non-div3
    elements of the High-v_2 Seam 5, 11 mod 16!), its G-predecessor p < n is forced to be W,
    and S(p) is forced to be L! -/
theorem minD_forces_S_Ginv_L (M : AlthoferModel) {n : Nat}
    (hodd : n % 2 = 1) (hge : n ≥ 5) (hndiv3 : n % 3 ≠ 0)
    (hminD : isMinD M n) :
    ∃ p : Nat, p % 2 = 1 ∧ p ≥ 3 ∧ p < n ∧ G_alt p = n ∧
      M.val p = .W ∧ M.val (S_alt p) = .L := by
  rcases hminD with ⟨hD, hmin⟩
  rcases G_inv_exists hodd hge hndiv3 with ⟨p, hp_odd, hp_ge3, hp_lt, hp_G⟩
  have hp_neD : M.val p ≠ .D := hmin p hp_odd hp_lt
  have hp_neL : M.val p ≠ .L := by
    intro hL
    have hW := ((M.ax_L p hp_odd hp_ge3).mp hL).2
    rw [hp_G] at hW
    rw [hD] at hW
    cases hW
  have hp_W : M.val p = .W := by
    cases hvp : M.val p
    · rfl
    · exact absurd hvp hp_neL
    · exact absurd hvp hp_neD
  have hS_or_G := (M.ax_W p hp_odd hp_ge3).mp hp_W
  have hS_L : M.val (S_alt p) = .L := by
    rcases hS_or_G with hS | hG
    · exact hS
    · rw [hp_G, hD] at hG; cases hG
  exact ⟨p, hp_odd, hp_ge3, hp_lt, hp_G, hp_W, hS_L⟩

-- ============================================================================
-- SECTION 2: Formal 3-Diamond Escalator Inductive Reduction of D = ∅
-- ============================================================================

private theorem pureDW_step_64k1 (M : AlthoferModel) (k : Nat) (hk : k ≥ 1)
    (hD : M.val (64 * k + 1) = .D) (hSW : M.val (S_alt (64 * k + 1)) = .W) :
    M.val (72 * k + 1) = .D ∧ M.val (S_alt (72 * k + 1)) = .W := by
  let x := 64 * k + 1
  have hS : S_alt x = 48 * k + 1 := eval_S_1 (a := 2) (by omega) (by omega) (by omega)
  have hG : G_alt x = 96 * k + 1 := by rw [eval_G_1 (by omega)]; omega
  have hSG : S_alt (96 * k + 1) = 72 * k + 1 := eval_S_1 (a := 2) (by omega) (by omega) (by omega)
  have hSS : S_alt (48 * k + 1) = 36 * k + 1 := eval_S_1 (a := 2) (by omega) (by omega) (by omega)
  have hGG : G_alt (96 * k + 1) = 144 * k + 1 := by rw [eval_G_1 (by omega)]; omega
  have h3d := three_diamond_64k1 k
  have hesc := three_diamond_D_escalator M.toGame (x := x)
    ⟨by omega, by omega⟩
    (by simp [AlthoferModel.toGame, hS]; omega)
    (by simp [AlthoferModel.toGame, hG]; omega)
    (by simp [AlthoferModel.toGame, hG, hSG]; omega)
    (by simp [AlthoferModel.toGame, hS, hSS]; omega)
    (by simp [AlthoferModel.toGame, hG, hGG]; omega)
    h3d.1 h3d.2.1 h3d.2.2 hD hSW
  rcases hesc with ⟨_, hSG_D, _, hSSG_W⟩
  simp only [AlthoferModel.toGame, hG, hSG] at hSG_D hSSG_W
  exact ⟨hSG_D, hSSG_W⟩

private theorem pureDW_step_64k63 (M : AlthoferModel) (k : Nat)
    (hD : M.val (64 * k + 63) = .D) (hSW : M.val (S_alt (64 * k + 63)) = .W) :
    M.val (72 * k + 71) = .D ∧ M.val (S_alt (72 * k + 71)) = .W := by
  let x := 64 * k + 63
  have hS : S_alt x = 48 * k + 47 := eval_S_3 (a := 2) (by omega) (by omega) (by omega)
  have hG : G_alt x = 96 * k + 95 := by rw [eval_G_3 (by omega)]; omega
  have hSG : S_alt (96 * k + 95) = 72 * k + 71 := eval_S_3 (a := 2) (by omega) (by omega) (by omega)
  have hSS : S_alt (48 * k + 47) = 36 * k + 35 := eval_S_3 (a := 2) (by omega) (by omega) (by omega)
  have hGG : G_alt (96 * k + 95) = 144 * k + 143 := by rw [eval_G_3 (by omega)]; omega
  have h3d := three_diamond_64k63 k
  have hesc := three_diamond_D_escalator M.toGame (x := x)
    ⟨by omega, by omega⟩
    (by simp [AlthoferModel.toGame, hS]; omega)
    (by simp [AlthoferModel.toGame, hG]; omega)
    (by simp [AlthoferModel.toGame, hG, hSG]; omega)
    (by simp [AlthoferModel.toGame, hS, hSS]; omega)
    (by simp [AlthoferModel.toGame, hG, hGG]; omega)
    h3d.1 h3d.2.1 h3d.2.2 hD hSW
  rcases hesc with ⟨_, hSG_D, _, hSSG_W⟩
  simp only [AlthoferModel.toGame, hG, hSG] at hSG_D hSSG_W
  exact ⟨hSG_D, hSSG_W⟩

private theorem pureDW_of_neW {M : AlthoferModel} {n : Nat}
    (hodd : n % 2 = 1) (hge : n ≥ 3) (hD : M.val n = .D)
    (hneW : M.val (S_alt n) ≠ .W) : M.val (S_alt n) = .D := by
  have hneL : M.val (S_alt n) ≠ .L := ((M.ax_D n hodd hge).mp hD).1
  cases hv : M.val (S_alt n)
  · exact absurd hv hneW
  · exact absurd hv hneL
  · rfl

private theorem pow2_mul_odd_mod64_ne0 {m u : Nat} (hm2 : m ≥ 2) (hm6 : m < 6) (hu : u % 2 = 1) :
    (2 ^ m * u) % 64 ≠ 0 := by
  -- 2^m divides 32, and u is odd, so (2^m * u) % 64 ≠ 0
  have hcases : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;> omega

private theorem pow2_ge4_of_ge2 {m : Nat} (hm : m ≥ 2) : 2 ^ m ≥ 4 := by
  have := Nat.pow_le_pow_right (by omega : 2 ≥ 1) hm; omega

private theorem pureDW_plus_ind (M : AlthoferModel)
    (hbase : ∀ y, y % 2 = 1 → y ≥ 3 → y % 64 ≠ 1 → y % 64 ≠ 63 → M.val y = .D → M.val (S_alt y) = .D) :
    ∀ m, ∀ u, m ≥ 2 → u % 2 = 1 → M.val (2 ^ m * u + 1) = .D → M.val (S_alt (2 ^ m * u + 1)) = .D := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro u hm2 hu hD
    have h2m4 : 2 ^ m ≥ 4 := pow2_ge4_of_ge2 hm2
    have hdiv4 : (2 ^ m * u) % 4 = 0 := by
      have hpow : 2 ^ m = 4 * 2 ^ (m - 2) := by
        have : m = (m - 2) + 2 := by omega
        conv => lhs; rw [this, Nat.pow_add]
        rw [Nat.mul_comm]
      rw [hpow, Nat.mul_assoc]; omega
    have hge3 : 2 ^ m * u + 1 ≥ 3 := by
      have : 4 * 1 ≤ 2 ^ m * u := Nat.mul_le_mul h2m4 (by omega)
      omega
    have hodd : (2 ^ m * u + 1) % 2 = 1 := by omega
    by_cases hm6 : m < 6
    · have hne0 := pow2_mul_odd_mod64_ne0 hm2 hm6 hu
      exact hbase _ hodd hge3 (by omega) (by omega) hD
    · -- m ≥ 6: write 2^m * u + 1 = 64 * k + 1 with k = 2^(m-6) * u ≥ 1
      have hge6 : m ≥ 6 := by omega
      let k := 2 ^ (m - 6) * u
      have hk_ge1 : k ≥ 1 := by
        have hpos : 2 ^ (m - 6) ≥ 1 := Nat.pow_pos (by omega)
        exact Nat.mul_pos hpos (by omega)
      have heq_n : 2 ^ m * u + 1 = 64 * k + 1 := by
        have hpow : 2 ^ m = 64 * 2 ^ (m - 6) := by
          have : m = (m - 6) + 6 := by omega
          conv => lhs; rw [this, Nat.pow_add]
          rw [Nat.mul_comm]
        dsimp only [k]; rw [hpow, Nat.mul_assoc]
      have heq_next : 72 * k + 1 = 2 ^ (m - 3) * (9 * u) + 1 := by
        have hpow : 2 ^ (m - 3) = 8 * 2 ^ (m - 6) := by
          have : m - 3 = (m - 6) + 3 := by omega
          conv => lhs; rw [this, Nat.pow_add]
          rw [Nat.mul_comm]
        dsimp only [k]
        rw [hpow]
        have h1 : 72 * (2 ^ (m - 6) * u) = 8 * 2 ^ (m - 6) * (9 * u) := by
          calc 72 * (2 ^ (m - 6) * u)
              = (8 * 9) * (2 ^ (m - 6) * u) := by rfl
            _ = 8 * (9 * (2 ^ (m - 6) * u)) := by rw [Nat.mul_assoc]
            _ = 8 * (2 ^ (m - 6) * (9 * u)) := by rw [Nat.mul_left_comm 9 (2 ^ (m - 6)) u]
            _ = 8 * 2 ^ (m - 6) * (9 * u) := by rw [← Nat.mul_assoc]
        omega
      apply pureDW_of_neW hodd hge3 hD
      intro hSW
      rw [heq_n] at hD hSW
      rcases pureDW_step_64k1 M k hk_ge1 hD hSW with ⟨hD', hSW'⟩
      rw [heq_next] at hD' hSW'
      have hnext_D := ih (m - 3) (by omega) (9 * u) (by omega) (by omega) hD'
      rw [hnext_D] at hSW'; cases hSW'

private theorem pureDW_minus_ind (M : AlthoferModel)
    (hbase : ∀ y, y % 2 = 1 → y ≥ 3 → y % 64 ≠ 1 → y % 64 ≠ 63 → M.val y = .D → M.val (S_alt y) = .D) :
    ∀ m, ∀ u, m ≥ 2 → u % 2 = 1 → M.val (2 ^ m * u - 1) = .D → M.val (S_alt (2 ^ m * u - 1)) = .D := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro u hm2 hu hD
    have h2m4 : 2 ^ m ≥ 4 := pow2_ge4_of_ge2 hm2
    have hge4 : 2 ^ m * u ≥ 4 := by
      have : 4 * 1 ≤ 2 ^ m * u := Nat.mul_le_mul h2m4 (by omega)
      omega
    have hdiv4 : (2 ^ m * u) % 4 = 0 := by
      have hpow : 2 ^ m = 4 * 2 ^ (m - 2) := by
        have : m = (m - 2) + 2 := by omega
        conv => lhs; rw [this, Nat.pow_add]
        rw [Nat.mul_comm]
      rw [hpow, Nat.mul_assoc]; omega
    have hge3 : 2 ^ m * u - 1 ≥ 3 := by omega
    have hodd : (2 ^ m * u - 1) % 2 = 1 := by omega
    by_cases hm6 : m < 6
    · have hne0 := pow2_mul_odd_mod64_ne0 hm2 hm6 hu
      exact hbase _ hodd hge3 (by omega) (by omega) hD
    · have hge6 : m ≥ 6 := by omega
      have hku_pos : 2 ^ (m - 6) * u ≥ 1 := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      let k := 2 ^ (m - 6) * u - 1
      have heq_n : 2 ^ m * u - 1 = 64 * k + 63 := by
        have hpow : 2 ^ m = 64 * 2 ^ (m - 6) := by
          have : m = (m - 6) + 6 := by omega
          conv => lhs; rw [this, Nat.pow_add]
          rw [Nat.mul_comm]
        dsimp only [k]; rw [hpow, Nat.mul_assoc]; omega
      have heq_next : 72 * k + 71 = 2 ^ (m - 3) * (9 * u) - 1 := by
        have hpow : 2 ^ (m - 3) = 8 * 2 ^ (m - 6) := by
          have : m - 3 = (m - 6) + 3 := by omega
          conv => lhs; rw [this, Nat.pow_add]
          rw [Nat.mul_comm]
        dsimp only [k]
        rw [hpow]
        have h1 : 72 * (2 ^ (m - 6) * u) = 8 * 2 ^ (m - 6) * (9 * u) := by
          calc 72 * (2 ^ (m - 6) * u)
              = (8 * 9) * (2 ^ (m - 6) * u) := by rfl
            _ = 8 * (9 * (2 ^ (m - 6) * u)) := by rw [Nat.mul_assoc]
            _ = 8 * (2 ^ (m - 6) * (9 * u)) := by rw [Nat.mul_left_comm 9 (2 ^ (m - 6)) u]
            _ = 8 * 2 ^ (m - 6) * (9 * u) := by rw [← Nat.mul_assoc]
        omega
      apply pureDW_of_neW hodd hge3 hD
      intro hSW
      rw [heq_n] at hD hSW
      rcases pureDW_step_64k63 M k hD hSW with ⟨hD', hSW'⟩
      rw [heq_next] at hD' hSW'
      have hnext_D := ih (m - 3) (by omega) (9 * u) (by omega) (by omega) hD'
      rw [hnext_D] at hSW'; cases hSW'

/-- Escalator Inductive Reduction Theorem:
    Pure-DW on the non-escalator residues (y ≢ ±1 mod 64) implies Pure-DW on ALL odd n ≥ 3! -/
theorem escalator_pureDW_reduction (M : AlthoferModel)
    (hbase : ∀ y, y % 2 = 1 → y ≥ 3 → y % 64 ≠ 1 → y % 64 ≠ 63 → M.val y = .D → M.val (S_alt y) = .D) :
    ∀ n, n % 2 = 1 → n ≥ 3 → M.val n = .D → M.val (S_alt n) = .D := by
  intro n hodd hge hD
  by_cases h4 : n % 4 = 1
  · have hpos : n - 1 > 0 := by omega
    rcases exists_pow2_mul_oddPart hpos with ⟨m, hm⟩
    have hu : oddPart (n - 1) % 2 = 1 := oddPart_odd_of_pos hpos
    have hm2 : m ≥ 2 := by
      cases m with
      | zero => simp at hm; omega
      | succ m1 =>
        cases m1 with
        | zero => simp at hm; omega
        | succ m2 => omega
    have hn_eq : n = 2 ^ m * oddPart (n - 1) + 1 := by omega
    rw [hn_eq] at hD ⊢
    exact pureDW_plus_ind M hbase m (oddPart (n - 1)) hm2 hu hD
  · have h4' : n % 4 = 3 := by omega
    have hpos : n + 1 > 0 := by omega
    rcases exists_pow2_mul_oddPart hpos with ⟨m, hm⟩
    have hu : oddPart (n + 1) % 2 = 1 := oddPart_odd_of_pos hpos
    have hm2 : m ≥ 2 := by
      cases m with
      | zero => simp at hm; omega
      | succ m1 =>
        cases m1 with
        | zero => simp at hm; omega
        | succ m2 => omega
    have hn_eq : n = 2 ^ m * oddPart (n + 1) - 1 := by omega
    rw [hn_eq] at hD ⊢
    exact pureDW_minus_ind M hbase m (oddPart (n + 1)) hm2 hu hD

/-- Master Reduction of the Althöfer Prize (D = ∅):
    If unconditional Pure-DW (x ∈ D ⇒ S(x) ∈ D, ZERO < n_0 hypothesis!) holds on all non-escalator
    odd integers y ≢ ±1 (mod 64), then the Althöfer game has ZERO draws (D = ∅)! -/
theorem pureDW_non_escalator_implies_no_draws (M : AlthoferModel)
    (hbase : ∀ y, y % 2 = 1 → y ≥ 3 → y % 64 ≠ 1 → y % 64 ≠ 63 → M.val y = .D → M.val (S_alt y) = .D) :
    ∀ n, n % 2 = 1 → M.val n ≠ .D := by
  have hall := escalator_pureDW_reduction M hbase
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hodd hD
    by_cases h1 : n = 1
    · subst h1; have := M.val_one; rw [this] at hD; cases hD
    · have hge3 : n ≥ 3 := by omega
      have hS_D := hall n hodd hge3 hD
      have hS_lt := S_alt_lt hodd hge3
      have hS_odd : S_alt n % 2 = 1 := S_alt_odd hodd
      exact ih (S_alt n) hS_lt hS_odd hS_D

-- ============================================================================
-- SECTION 3: Exact (2, 3)-Adic Bit-Packed Verifier & Counting Theorem (3 * 2^m k + r)
-- ============================================================================

def verifyCertFast3 (c : MinDCert) : Bool :=
  let A0 := 3 * 2 ^ c.m
  let rootOk :=
    match c.verts with
    | (a0, b0) :: _ => (a0 == A0) && (b0 == c.r)
    | [] => false
  let edgesOk := c.edges.all (fun e => edgeFits e && checkEdge c.verts e)
  let ms0 := packMasks (initMasksAux A0 c.r 0 c.verts)
  rootOk && edgesOk && checkRefFast c.verts.length c.edges.length (packEdges c.edges) ms0 c.proof

theorem verifyCertFast3_sound (c : MinDCert) (h : verifyCertFast3 c = true) :
    ∀ (M : AlthoferModel) (k : Nat), k ≥ 1 → ¬ isMinD M (3 * 2 ^ c.m * k + c.r) := by
  intro M k hk ⟨hD, hmin⟩
  unfold verifyCertFast3 at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hroot, hedges⟩, htree⟩
  cases hvs : c.verts with
  | nil => simp [hvs] at hroot
  | cons v0 rest =>
    rcases v0 with ⟨a0, b0⟩
    simp only [hvs, Bool.and_eq_true, beq_iff_eq] at hroot
    rcases hroot with ⟨ha0, hb0⟩
    subst ha0; subst hb0
    have hall : ∀ e ∈ c.edges, edgeFits e = true ∧ checkEdge c.verts e = true := by
      intro e he
      have := (List.all_eq_true.mp hedges) e he
      simp only [Bool.and_eq_true] at this
      exact this
    have hfits : ∀ e ∈ c.edges, edgeFits e = true := fun e he => (hall e he).1
    have hedges' : ∀ e ∈ c.edges, checkEdge c.verts e = true := fun e he => (hall e he).2
    have hlen0 : (initMasksAux (3 * 2 ^ c.m) c.r 0 c.verts).length = c.verts.length :=
      initMasksAux_length _ _ _ _
    have hsat0 : AllSatN M c.verts k (packMasks (initMasksAux (3 * 2 ^ c.m) c.r 0 c.verts)) := by
      intro i hi
      have hi_m : i < (initMasksAux (3 * 2 ^ c.m) c.r 0 c.verts).length := by omega
      rw [getM_packMasks _ i hi_m]
      cases i with
      | zero =>
        simp only [hvs, initMasksAux, evalVert, List.getElem_cons_zero, List.getElem?_cons_zero]
        exact satMask_four_of_D hD
      | succ i' =>
        have hi' : i' < rest.length := by simp [hvs] at hi; omega
        have hget := initMasksAux_get_pos (3 * 2 ^ c.m) c.r 0 rest i' hi'
        have hidx : (initMasksAux (3 * 2 ^ c.m) c.r 0 c.verts)[i' + 1] =
            (initMasksAux (3 * 2 ^ c.m) c.r 1 rest)[i']'(by rw [initMasksAux_length]; exact hi') := by
          simp [hvs, initMasksAux]
        have hget2 : getMask (initMasksAux (3 * 2 ^ c.m) c.r 1 rest) i' =
            (initMasksAux (3 * 2 ^ c.m) c.r 1 rest)[i']'(by rw [initMasksAux_length]; exact hi') := by
          unfold getMask
          rw [List.getElem?_eq_getElem (by rw [initMasksAux_length]; exact hi')]
        rw [hidx, ← hget2, hget]
        have hev : evalVert c.verts k (i' + 1) = rest[i'].1 * k + rest[i'].2 := by
          simp [hvs, evalVert, List.getElem?_eq_getElem hi']
        rw [hev]
        dsimp only
        split
        · rename_i hcond
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          rcases hcond with ⟨⟨hlt, ha_ev⟩, hb_odd⟩
          have hodd_v : (rest[i'].1 * k + rest[i'].2) % 2 = 1 := by
            have : (rest[i'].1 * k) % 2 = 0 := by rw [Nat.mul_mod, ha_ev]; simp
            omega
          have hlt_v : rest[i'].1 * k + rest[i'].2 < 3 * 2 ^ c.m * k + c.r :=
            isLtRoot_sound hlt hk
          exact satMask_three_of_ne_D (hmin _ hodd_v hlt_v)
        · exact satMask_seven _
    exact checkRefFast_sound hk hedges' hfits c.proof _ hsat0 htree

def checkCover3 (m r : Nat) : CoverTree → Bool
  | .open_ => true
  | .excl c => (c.m == m) && (c.r == r) && verifyCertFast3 c
  | .branch lo hi => checkCover3 (m + 1) r lo && checkCover3 (m + 1) (r + 3 * 2 ^ m) hi

@[simp] theorem checkCover3_open (m r : Nat) : checkCover3 m r .open_ = true := rfl

@[simp] theorem checkCover3_branch (m r : Nat) (lo hi : CoverTree) :
    checkCover3 m r (.branch lo hi) =
      (checkCover3 (m + 1) r lo && checkCover3 (m + 1) (r + 3 * 2 ^ m) hi) := rfl

def inCover3 (m r : Nat) : CoverTree → Nat → Bool
  | .open_, _ => false
  | .excl _, n => (n % (3 * 2 ^ m) == r) && (n >= 3 * 2 ^ m + r)
  | .branch lo hi, n =>
    if (n / (3 * 2 ^ m)) % 2 == 0 then inCover3 (m + 1) r lo n
    else inCover3 (m + 1) (r + 3 * 2 ^ m) hi n

theorem coverTree3_sound (t : CoverTree) :
    ∀ (m r : Nat), checkCover3 m r t = true →
      ∀ (M : AlthoferModel) (n : Nat), inCover3 m r t n = true → ¬ isMinD M n := by
  induction t with
  | open_ => intro m r _ M n hin; simp [inCover3] at hin
  | excl c =>
    intro m r hchk M n hin
    simp only [checkCover3, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨hcm, hcr⟩, hvc⟩
    simp only [inCover3, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hin
    rcases hin with ⟨hmod, hge⟩
    have hpos : 3 * 2 ^ m > 0 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    have hdiv_ge1 : n / (3 * 2 ^ m) ≥ 1 := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
    have hn_eq : n = 3 * 2 ^ c.m * (n / (3 * 2 ^ m)) + c.r := by
      rw [hcm, hcr]
      have hdm := Nat.div_add_mod n (3 * 2 ^ m)
      omega
    rw [hn_eq]
    exact verifyCertFast3_sound c hvc M (n / (3 * 2 ^ m)) hdiv_ge1
  | branch lo hi ihLo ihHi =>
    intro m r hchk M n hin
    simp only [checkCover3, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hlo, hhi⟩
    unfold inCover3 at hin
    split at hin
    · exact ihLo (m + 1) r hlo M n hin
    · exact ihHi (m + 1) (r + 3 * 2 ^ m) hhi M n hin

def inCoverMod3 (m r : Nat) : CoverTree → Nat → Bool
  | .open_, _ => false
  | .excl _, x => x % (3 * 2 ^ m) == r
  | .branch lo hi, x =>
    if (x / (3 * 2 ^ m)) % 2 == 0 then inCoverMod3 (m + 1) r lo x
    else inCoverMod3 (m + 1) (r + 3 * 2 ^ m) hi x

theorem inCover3_of_inCoverMod3 (t : CoverTree) :
    ∀ (M_max m r : Nat), checkDepth M_max m t = true → r < 3 * 2 ^ m →
      ∀ (n : Nat), n ≥ 3 * 2 ^ (M_max + 1) → inCoverMod3 m r t n = true → inCover3 m r t n = true := by
  induction t with
  | open_ => intro _ _ _ _ _ _ _ h; simp [inCoverMod3] at h
  | excl c =>
    intro M_max m r hd hr n hn hm
    simp only [checkDepth, decide_eq_true_eq] at hd
    simp only [inCoverMod3, beq_iff_eq] at hm
    simp only [inCover3, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    refine ⟨hm, ?_⟩
    have hpow : 2 ^ m ≤ 2 ^ M_max := Nat.pow_le_pow_right (by omega) hd
    have hpow2 : 2 ^ (M_max + 1) = 2 * 2 ^ M_max := by rw [Nat.pow_succ]; omega
    omega
  | branch lo hi ihLo ihHi =>
    intro M_max m r hd hr n hn hm
    simp only [checkDepth, Bool.and_eq_true, decide_eq_true_eq] at hd
    rcases hd with ⟨⟨_, hd1⟩, hd2⟩
    have hpow : 3 * 2 ^ (m + 1) = 3 * 2 ^ m + 3 * 2 ^ m := by rw [Nat.pow_succ]; omega
    unfold inCoverMod3 at hm
    unfold inCover3
    split at hm
    · rename_i h0
      simp only [h0, ↓reduceIte]
      exact ihLo M_max (m + 1) r hd1 (by omega) n hn hm
    · rename_i h0
      simp only [h0]
      exact ihHi M_max (m + 1) (r + 3 * 2 ^ m) hd2 (by omega) n hn hm

private theorem countP_range_two_mul3 (p : Nat → Bool) (N : Nat) :
    (List.range (2 * N)).countP p =
      (List.range N).countP (fun q => p (2 * q)) +
      (List.range N).countP (fun q => p (2 * q + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : 2 * (N + 1) = 2 * N + 1 + 1 := by omega
    rw [h1, List.range_succ, List.range_succ, List.countP_append, List.countP_append]
    rw [List.range_succ, List.countP_append, List.countP_append]
    simp only [List.countP_cons, List.countP_nil]
    omega

/-- Exact count of residue classes `q * (3 * 2^m) + r` (`0 ≤ q < 2^(M_max - m)`) excluded by `t`. -/
def countInRange3 (M_max m r : Nat) (t : CoverTree) : Nat :=
  (List.range (2 ^ (M_max - m))).countP (fun q => inCoverMod3 m r t (q * (3 * 2 ^ m) + r))

theorem countInRange3_eq_coverCount (t : CoverTree) :
    ∀ (M_max m r : Nat), checkDepth M_max m t = true → r < 3 * 2 ^ m →
      countInRange3 M_max m r t = coverCount M_max m t := by
  induction t with
  | open_ => intro M_max m r _ _; unfold countInRange3 coverCount inCoverMod3; simp
  | excl c =>
    intro M_max m r _ hr
    unfold countInRange3 coverCount inCoverMod3
    have hall : ∀ q ∈ List.range (2 ^ (M_max - m)), ((q * (3 * 2 ^ m) + r) % (3 * 2 ^ m) == r) = true := by
      intro q _
      simp only [beq_iff_eq]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    rw [List.countP_eq_length.mpr hall, List.length_range]
  | branch lo hi ihLo ihHi =>
    intro M_max m r hd hr
    simp only [checkDepth, Bool.and_eq_true, decide_eq_true_eq] at hd
    rcases hd with ⟨⟨hm_lt, hd1⟩, hd2⟩
    have hpow_diff : 2 ^ (M_max - m) = 2 * 2 ^ (M_max - (m + 1)) := by
      have hexp : M_max - m = (M_max - (m + 1)) + 1 := by omega
      rw [hexp, Nat.pow_succ]; omega
    have hpow_m : 3 * 2 ^ (m + 1) = 2 * (3 * 2 ^ m) := by rw [Nat.pow_succ]; omega
    have hpos : 3 * 2 ^ m > 0 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    unfold countInRange3 coverCount
    rw [hpow_diff, countP_range_two_mul3]
    have hEven : ∀ q, inCoverMod3 m r (.branch lo hi) (2 * q * (3 * 2 ^ m) + r) =
        inCoverMod3 (m + 1) r lo (q * (3 * 2 ^ (m + 1)) + r) := by
      intro q
      conv => lhs; unfold inCoverMod3
      have hdiv : (2 * q * (3 * 2 ^ m) + r) / (3 * 2 ^ m) = 2 * q := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hr]; omega
      have hmod2 : ((2 * q * (3 * 2 ^ m) + r) / (3 * 2 ^ m)) % 2 = 0 := by rw [hdiv]; omega
      simp only [hmod2, beq_self_eq_true, ↓reduceIte]
      have heq : 2 * q * (3 * 2 ^ m) + r = q * (3 * 2 ^ (m + 1)) + r := by
        rw [hpow_m, Nat.mul_comm 2 q, Nat.mul_assoc]
      rw [heq]
    have hOdd : ∀ q, inCoverMod3 m r (.branch lo hi) ((2 * q + 1) * (3 * 2 ^ m) + r) =
        inCoverMod3 (m + 1) (r + 3 * 2 ^ m) hi (q * (3 * 2 ^ (m + 1)) + (r + 3 * 2 ^ m)) := by
      intro q
      conv => lhs; unfold inCoverMod3
      have hdiv : ((2 * q + 1) * (3 * 2 ^ m) + r) / (3 * 2 ^ m) = 2 * q + 1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hr]; omega
      have hmod2 : (((2 * q + 1) * (3 * 2 ^ m) + r) / (3 * 2 ^ m)) % 2 = 1 := by rw [hdiv]; omega
      have hne : ((((2 * q + 1) * (3 * 2 ^ m) + r) / (3 * 2 ^ m)) % 2 == 0) = false := by
        rw [hmod2]; rfl
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have heq : (2 * q + 1) * (3 * 2 ^ m) + r = q * (3 * 2 ^ (m + 1)) + (r + 3 * 2 ^ m) := by
        rw [Nat.add_mul, Nat.one_mul, hpow_m, Nat.mul_comm 2 q, Nat.mul_assoc]; omega
      rw [heq]
    simp only [hEven, hOdd]
    have h1 := ihLo M_max (m + 1) r hd1 (by omega)
    have h2 := ihHi M_max (m + 1) (r + 3 * 2 ^ m) hd2 (by omega)
    unfold countInRange3 at h1 h2
    rw [h1, h2]

/-- Combined 3-way mod-6 odd-residue membership test: partitions ALL odd integers into
    `n % 6 = 1` (t1), `n % 6 = 3` (t3), and `n % 6 = 5` (t5). -/
def inCoverMod6 (t1 t3 t5 : CoverTree) (n : Nat) : Bool :=
  match n % 6 with
  | 1 => inCoverMod3 1 1 t1 n
  | 3 => inCoverMod3 1 3 t3 n
  | 5 => inCoverMod3 1 5 t5 n
  | _ => false

/-- Exact count of ALL odd residue classes mod `3 * 2^M_max` (out of `3 * 2^(M_max - 1)`)
    excluded by `(t1, t3, t5)`. -/
def countOddMod6 (M_max : Nat) (t1 t3 t5 : CoverTree) : Nat :=
  (List.range (3 * 2 ^ (M_max - 1))).countP (fun q => inCoverMod6 t1 t3 t5 (2 * q + 1))

private theorem countP_range_three_mul (p : Nat → Bool) (N : Nat) :
    (List.range (3 * N)).countP p =
      (List.range N).countP (fun q => p (3 * q)) +
      (List.range N).countP (fun q => p (3 * q + 1)) +
      (List.range N).countP (fun q => p (3 * q + 2)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : 3 * (N + 1) = 3 * N + 1 + 1 + 1 := by omega
    rw [h1, List.range_succ, List.range_succ, List.range_succ,
        List.countP_append, List.countP_append, List.countP_append]
    rw [List.range_succ, List.countP_append, List.countP_append, List.countP_append]
    simp only [List.countP_cons, List.countP_nil]
    omega

theorem countOddMod6_eq (M_max : Nat) (t1 t3 t5 : CoverTree)
    (hd1 : checkDepth M_max 1 t1 = true)
    (hd3 : checkDepth M_max 1 t3 = true)
    (hd5 : checkDepth M_max 1 t5 = true) :
    countOddMod6 M_max t1 t3 t5 =
      coverCount M_max 1 t1 + coverCount M_max 1 t3 + coverCount M_max 1 t5 := by
  unfold countOddMod6
  rw [countP_range_three_mul]
  have h1 : (List.range (2 ^ (M_max - 1))).countP (fun q => inCoverMod6 t1 t3 t5 (2 * (3 * q) + 1)) =
      countInRange3 M_max 1 1 t1 := by
    unfold countInRange3
    congr 1; funext q
    have heq : 2 * (3 * q) + 1 = q * (3 * 2 ^ 1) + 1 := by omega
    simp [inCoverMod6, heq]
  have h3 : (List.range (2 ^ (M_max - 1))).countP (fun q => inCoverMod6 t1 t3 t5 (2 * (3 * q + 1) + 1)) =
      countInRange3 M_max 1 3 t3 := by
    unfold countInRange3
    congr 1; funext q
    have heq : 2 * (3 * q + 1) + 1 = q * (3 * 2 ^ 1) + 3 := by omega
    simp [inCoverMod6, heq]
  have h5 : (List.range (2 ^ (M_max - 1))).countP (fun q => inCoverMod6 t1 t3 t5 (2 * (3 * q + 2) + 1)) =
      countInRange3 M_max 1 5 t5 := by
    unfold countInRange3
    congr 1; funext q
    have heq : 2 * (3 * q + 2) + 1 = q * (3 * 2 ^ 1) + 5 := by omega
    simp [inCoverMod6, heq]
  rw [h1, h3, h5,
      countInRange3_eq_coverCount t1 M_max 1 1 hd1 (by omega),
      countInRange3_eq_coverCount t3 M_max 1 3 hd3 (by omega),
      countInRange3_eq_coverCount t5 M_max 1 5 hd5 (by omega)]

theorem not_minD_of_inCoverMod6 (M_max : Nat) (t1 t3 t5 : CoverTree)
    (hc1 : checkCover3 1 1 t1 = true) (hd1 : checkDepth M_max 1 t1 = true)
    (hc3 : checkCover3 1 3 t3 = true) (hd3 : checkDepth M_max 1 t3 = true)
    (hc5 : checkCover3 1 5 t5 = true) (hd5 : checkDepth M_max 1 t5 = true)
    (M : AlthoferModel) (n : Nat) (hn : n ≥ 3 * 2 ^ (M_max + 1))
    (hin : inCoverMod6 t1 t3 t5 n = true) : ¬ isMinD M n := by
  unfold inCoverMod6 at hin
  match hm : n % 6 with
  | 1 =>
    simp only [hm] at hin
    exact coverTree3_sound t1 1 1 hc1 M n (inCover3_of_inCoverMod3 t1 M_max 1 1 hd1 (by omega) n hn hin)
  | 3 =>
    simp only [hm] at hin
    exact coverTree3_sound t3 1 3 hc3 M n (inCover3_of_inCoverMod3 t3 M_max 1 3 hd3 (by omega) n hn hin)
  | 5 =>
    simp only [hm] at hin
    exact coverTree3_sound t5 1 5 hc5 M n (inCover3_of_inCoverMod3 t5 M_max 1 5 hd5 (by omega) n hn hin)
  | 0 => simp [hm] at hin
  | 2 => simp [hm] at hin
  | 4 => simp [hm] at hin
  | k + 6 => omega

end AlthoferBackward

#print axioms AlthoferBackward.G_inv_exists
#print axioms AlthoferBackward.minD_forces_S_Ginv_L
#print axioms AlthoferBackward.escalator_pureDW_reduction
#print axioms AlthoferBackward.pureDW_non_escalator_implies_no_draws
#print axioms AlthoferBackward.verifyCertFast3_sound
#print axioms AlthoferBackward.coverTree3_sound
#print axioms AlthoferBackward.countOddMod6_eq
#print axioms AlthoferBackward.not_minD_of_inCoverMod6
