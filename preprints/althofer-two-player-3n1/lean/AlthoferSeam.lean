/-
  AlthoferSeam.lean — Structural Forcing Theorems on the High-v2 Seam (n ≡ 5, 11 mod 16)
  and the Universal Depth-2 Pure-DW Barrier (Pure Lean 4.36.0 Init; zero `sorry`, zero
  `native_decide`, zero custom axioms).

  Proves:
    1. Universal Depth-2 Contraction (`S2_G_alt_lt`):
         For ALL odd n ≥ 5, S(S(G(n))) < n  (27/32 contraction ceiling!).
    2. Universal Depth-2 Pure-DW Barrier (`minD_forces_G_or_SG_DW`):
         For ALL odd n ≥ 5, isMinD M n → isModeDW M (G(n)) ∨ isModeDW M (S(G(n))).
    3. Exact 1-Step High-v2 Seam Escape Classification:
         - `G_seam_5_27_pillar2`: n ≡ 5, 27 (mod 32) → G(n) ≡ 7, 9 (mod 16) (100% Pillar 2: S^2(G(n)) = S(G^2(n)))
         - `G_seam_11_21_pillar1`: n ≡ 11, 21 (mod 32) → G(n) ≡ 1, 15 (mod 16) (100% Pillar 1: S(G^2(n)) = G(S(G(n))))
         - `G_seam_escapes_seam`: 100% of the High-v2 Seam escapes the Seam in 1 G-step!
         - `G2_seam_11_21_escapes_seam`: n ≡ 11, 21 (mod 32) stays outside the Seam for 2 G-steps!
         - `G2_seam_reentry_iff`: among ALL High-v2 Seam residues, G^2(n) re-enters the Seam
           IF AND ONLY IF n ≡ 5 or 59 (mod 64) (1/32 of odd integers).
    4. Exact High-v2 Seam Mode-DW Wave Theorems (for ALL n, zero k ≥ 1 restriction!):
         - `seam_5_27_forces_double_DW`:
             n ≡ 5, 27 (mod 32) ∧ isMinD M n →
               M.val (G(n)) = D ∧ M.val (S^2(G(n))) = W ∧
               (isModeDW M (S(G(n))) ∨ (isModeDW M (G(n)) ∧ isModeDW M (G^2(n)))).
         - `seam_11_21_forces_DW_dichotomy`:
             n ≡ 11, 21 (mod 32) ∧ isMinD M n →
               M.val (G(n)) = D ∧
               ((isModeDW M (G(n)) ∧ M.val (G^2(n)) = D ∧ M.val (S^2(G(n))) = L) ∨
                (isModeDW M (S(G(n))) ∧ M.val (S(G^2(n))) = D)).
         - `seam_not_minD_of_pureDW_children` & `seam_5_27_not_minD_of_pureDW_SG_GG`:
             100% of the High-v2 Seam reduces to Pure-DW on depth-≤2 G-children,
             completely independent of v_2(3n ± 1) (even v_2 = 14 or v_2 = 1000!).
-/

import AlthoferTrichotomy

namespace AlthoferSeam

open AlthoferGame AlthoferTrichotomy

-- ============================================================================
-- SECTION 1: Universal Depth-2 Contraction & Universal Pure-DW Barrier
-- ============================================================================

/-- Mode DW predicate: x is a draw whose shrinking move S(x) is a win (forcing G(x) = D). -/
def isModeDW (M : AlthoferModel) (x : Nat) : Prop :=
  M.val x = .D ∧ M.val (S_alt x) = .W

/-- Universal 3/4 upper bound on S_alt for every odd integer. -/
theorem S_alt_le_three_quarters {n : Nat} (hn : n % 2 = 1) : 4 * S_alt n ≤ 3 * n + 1 := by
  unfold S_alt
  split
  · rename_i h1
    have hdiv : 3 * n + 1 = 4 * ((3 * n + 1) / 4) := by omega
    have hpos : (3 * n + 1) / 4 > 0 := by omega
    rw [hdiv, oddPart_four_mul hpos]
    have hle := oddPart_le ((3 * n + 1) / 4)
    omega
  · rename_i h3
    have hdiv : 3 * n - 1 = 4 * ((3 * n - 1) / 4) := by omega
    have hpos : (3 * n - 1) / 4 > 0 := by omega
    rw [hdiv, oddPart_four_mul hpos]
    have hle := oddPart_le ((3 * n - 1) / 4)
    omega

/-- Universal 3/2 upper bound on G_alt for every odd integer. -/
theorem G_alt_le_three_halves {n : Nat} (hn : n % 2 = 1) : 2 * G_alt n ≤ 3 * n + 1 := by
  unfold G_alt
  split <;> omega

/-- Universal Depth-2 Contraction: S(S(G(n))) < n for EVERY odd integer n ≥ 5! -/
theorem S2_G_alt_lt {n : Nat} (hn : n % 2 = 1) (hge : n ≥ 5) :
    S_alt (S_alt (G_alt n)) < n := by
  have hG_odd : G_alt n % 2 = 1 := G_alt_odd hn
  have hSG_odd : S_alt (G_alt n) % 2 = 1 := S_alt_odd hG_odd
  have h1 : 2 * G_alt n ≤ 3 * n + 1 := G_alt_le_three_halves hn
  have h2 : 4 * S_alt (G_alt n) ≤ 3 * G_alt n + 1 := S_alt_le_three_quarters hG_odd
  have h3 : 4 * S_alt (S_alt (G_alt n)) ≤ 3 * S_alt (G_alt n) + 1 := S_alt_le_three_quarters hSG_odd
  omega

/-- Every minimal draw n ≥ 3 has S(n) = W and G(n) = D. -/
theorem minD_forces_G_D_and_S_W (M : AlthoferModel) {n : Nat}
    (hn : n % 2 = 1) (hge : n ≥ 3) (hminD : isMinD M n) :
    M.val (S_alt n) = .W ∧ M.val (G_alt n) = .D := by
  rcases hminD with ⟨hD, hmin⟩
  have hS_odd : S_alt n % 2 = 1 := S_alt_odd hn
  have hS_lt : S_alt n < n := S_alt_lt hn hge
  have hS_neD : M.val (S_alt n) ≠ .D := hmin _ hS_odd hS_lt
  rcases (M.ax_D n hn hge).mp hD with ⟨hS_neL, _, hSD | hGD⟩
  · exact absurd hSD hS_neD
  · have hS_W : M.val (S_alt n) = .W := by
      cases hv : M.val (S_alt n)
      · rfl
      · exact absurd hv hS_neL
      · exact absurd hv hS_neD
    exact ⟨hS_W, hGD⟩

/-- Universal Depth-2 Pure-DW Barrier:
    For EVERY odd n ≥ 5, if n = min(D), then either G(n) ∈ DW or S(G(n)) ∈ DW! -/
theorem minD_forces_G_or_SG_DW (M : AlthoferModel) {n : Nat}
    (hn : n % 2 = 1) (hge : n ≥ 5) (hminD : isMinD M n) :
    isModeDW M (G_alt n) ∨ isModeDW M (S_alt (G_alt n)) := by
  have hG_D : M.val (G_alt n) = .D := (minD_forces_G_D_and_S_W M hn (by omega) hminD).2
  have hG_odd : G_alt n % 2 = 1 := G_alt_odd hn
  have hG_ge3 : G_alt n ≥ 3 := by have := lt_G_alt hn (by omega); omega
  have hSG_odd : S_alt (G_alt n) % 2 = 1 := S_alt_odd hG_odd
  have hSG_neL : M.val (S_alt (G_alt n)) ≠ .L := ((M.ax_D _ hG_odd hG_ge3).mp hG_D).1
  cases hSG : M.val (S_alt (G_alt n))
  · exact Or.inl ⟨hG_D, hSG⟩
  · exact absurd hSG hSG_neL
  · have hSG_ge3 : S_alt (G_alt n) ≥ 3 := by
      by_cases h1 : S_alt (G_alt n) = 1
      · rw [h1, M.val_one] at hSG; cases hSG
      · omega
    have hS2G_odd : S_alt (S_alt (G_alt n)) % 2 = 1 := S_alt_odd hSG_odd
    have hS2G_lt : S_alt (S_alt (G_alt n)) < n := S2_G_alt_lt hn hge
    have hS2G_neD : M.val (S_alt (S_alt (G_alt n))) ≠ .D := hminD.2 _ hS2G_odd hS2G_lt
    have hS2G_neL : M.val (S_alt (S_alt (G_alt n))) ≠ .L := ((M.ax_D _ hSG_odd hSG_ge3).mp hSG).1
    have hS2G_W : M.val (S_alt (S_alt (G_alt n))) = .W := by
      cases hv : M.val (S_alt (S_alt (G_alt n)))
      · rfl
      · exact absurd hv hS2G_neL
      · exact absurd hv hS2G_neD
    exact Or.inr ⟨hSG, hS2G_W⟩

-- ============================================================================
-- SECTION 2: Exact High-v2 Seam Escape Classification (mod 32 & mod 64)
-- ============================================================================

/-- Half of the High-v2 Seam (n ≡ 5, 27 mod 32) lands 100% in Pillar 2 (G(n) ≡ 7, 9 mod 16). -/
theorem G_seam_5_27_pillar2 {n : Nat} (hmod : n % 32 = 5 ∨ n % 32 = 27) :
    (G_alt n % 16 = 7 ∨ G_alt n % 16 = 9) ∧
    S_alt (S_alt (G_alt n)) = S_alt (G_alt (G_alt n)) := by
  rcases hmod with h5 | h27
  · have hG : G_alt n = 16 * (3 * (n / 32)) + 7 := by
      rw [eval_G_1 (by omega)]; omega
    rw [hG]
    exact ⟨Or.inl (by omega), SS_eq_SG_16k7 (3 * (n / 32))⟩
  · have hG : G_alt n = 16 * (3 * (n / 32) + 2) + 9 := by
      rw [eval_G_3 (by omega)]; omega
    rw [hG]
    exact ⟨Or.inr (by omega), SS_eq_SG_16k9 (3 * (n / 32) + 2)⟩

/-- The other half of the High-v2 Seam (n ≡ 11, 21 mod 32) lands 100% in Pillar 1 (G(n) ≡ 1, 15 mod 16). -/
theorem G_seam_11_21_pillar1 {n : Nat} (hmod : n % 32 = 11 ∨ n % 32 = 21) :
    (G_alt n % 16 = 1 ∨ G_alt n % 16 = 15) ∧
    S_alt (G_alt (G_alt n)) = G_alt (S_alt (G_alt n)) := by
  rcases hmod with h11 | h21
  · have hG : G_alt n = 16 * (3 * (n / 32) + 1) + 1 := by
      rw [eval_G_3 (by omega)]; omega
    rw [hG]
    exact ⟨Or.inl (by omega), comm_16k1 (3 * (n / 32) + 1)⟩
  · have hG : G_alt n = 16 * (3 * (n / 32) + 1) + 15 := by
      rw [eval_G_1 (by omega)]; omega
    rw [hG]
    exact ⟨Or.inr (by omega), comm_16k15 (3 * (n / 32) + 1)⟩

/-- 100% of the High-v2 Seam escapes the High-v2 Seam in a single G-step! -/
theorem G_seam_escapes_seam {n : Nat} (hn : n % 2 = 1) (hseam : isHighV2Seam n) :
    ¬ isHighV2Seam (G_alt n) := by
  rw [isHighV2Seam_iff hn] at hseam
  rw [isHighV2Seam_iff (G_alt_odd hn)]
  have h32 : (n % 32 = 5 ∨ n % 32 = 27) ∨ (n % 32 = 11 ∨ n % 32 = 21) := by omega
  rcases h32 with h | h
  · have h16 := (G_seam_5_27_pillar2 h).1; omega
  · have h16 := (G_seam_11_21_pillar1 h).1; omega

/-- On n ≡ 11, 21 (mod 32), BOTH G(n) AND G^2(n) remain outside the High-v2 Seam! -/
theorem G2_seam_11_21_escapes_seam {n : Nat} (hmod : n % 32 = 11 ∨ n % 32 = 21) :
    ¬ isHighV2Seam (G_alt (G_alt n)) := by
  have hn : n % 2 = 1 := by omega
  rw [isHighV2Seam_iff (G_alt_odd (G_alt_odd hn))]
  rcases hmod with h11 | h21
  · have hG : G_alt n = 48 * (n / 32) + 17 := by rw [eval_G_3 (by omega)]; omega
    have hGG : G_alt (G_alt n) = 72 * (n / 32) + 25 := by
      rw [hG, eval_G_1 (by omega)]; omega
    omega
  · have hG : G_alt n = 48 * (n / 32) + 31 := by rw [eval_G_1 (by omega)]; omega
    have hGG : G_alt (G_alt n) = 72 * (n / 32) + 47 := by
      rw [hG, eval_G_3 (by omega)]; omega
    omega

/-- Exact 2-step High-v2 Seam Re-Entry Classification:
    Among ALL High-v2 Seam integers, G^2(n) re-enters the High-v2 Seam IF AND ONLY IF
    n ≡ 5 or 59 (mod 64) (density 1/32 of odd integers). -/
theorem G2_seam_reentry_iff {n : Nat} (hn : n % 2 = 1) (hseam : isHighV2Seam n) :
    isHighV2Seam (G_alt (G_alt n)) ↔ (n % 64 = 5 ∨ n % 64 = 59) := by
  rw [isHighV2Seam_iff hn] at hseam
  rw [isHighV2Seam_iff (G_alt_odd (G_alt_odd hn))]
  have h32 : n % 32 = 5 ∨ n % 32 = 27 ∨ n % 32 = 11 ∨ n % 32 = 21 := by omega
  rcases h32 with h5 | h27 | h11 | h21
  · have hG : G_alt n = 48 * (n / 32) + 7 := by rw [eval_G_1 (by omega)]; omega
    have hGG : G_alt (G_alt n) = 72 * (n / 32) + 11 := by
      rw [hG, eval_G_3 (by omega)]; omega
    omega
  · have hG : G_alt n = 48 * (n / 32) + 41 := by rw [eval_G_3 (by omega)]; omega
    have hGG : G_alt (G_alt n) = 72 * (n / 32) + 61 := by
      rw [hG, eval_G_1 (by omega)]; omega
    omega
  · have hG : G_alt n = 48 * (n / 32) + 17 := by rw [eval_G_3 (by omega)]; omega
    have hGG : G_alt (G_alt n) = 72 * (n / 32) + 25 := by
      rw [hG, eval_G_1 (by omega)]; omega
    omega
  · have hG : G_alt n = 48 * (n / 32) + 31 := by rw [eval_G_1 (by omega)]; omega
    have hGG : G_alt (G_alt n) = 72 * (n / 32) + 47 := by
      rw [hG, eval_G_3 (by omega)]; omega
    omega

-- ============================================================================
-- SECTION 3: Exact High-v2 Seam Mode-DW Wave Forcing Theorems
-- ============================================================================

private theorem seam_5_27_SG_ge3 {n : Nat} (hmod : n % 32 = 5 ∨ n % 32 = 27) :
    S_alt (G_alt n) ≥ 3 := by
  rcases hmod with h5 | h27
  · have hG : G_alt n = 48 * (n / 32) + 7 := by rw [eval_G_1 (by omega)]; omega
    have hSG : S_alt (G_alt n) = 36 * (n / 32) + 5 := by
      rw [hG]; exact eval_S_3 (a := 2) (by omega) (by omega) (by omega)
    omega
  · have hG : G_alt n = 48 * (n / 32) + 41 := by rw [eval_G_3 (by omega)]; omega
    have hSG : S_alt (G_alt n) = 36 * (n / 32) + 31 := by
      rw [hG]; exact eval_S_1 (a := 2) (by omega) (by omega) (by omega)
    omega

private theorem seam_11_21_SG_ge3 {n : Nat} (hmod : n % 32 = 11 ∨ n % 32 = 21) :
    S_alt (G_alt n) ≥ 3 := by
  rcases hmod with h11 | h21
  · have hG : G_alt n = 48 * (n / 32) + 17 := by rw [eval_G_3 (by omega)]; omega
    have hSG : S_alt (G_alt n) = 36 * (n / 32) + 13 := by
      rw [hG]; exact eval_S_1 (a := 2) (by omega) (by omega) (by omega)
    omega
  · have hG : G_alt n = 48 * (n / 32) + 31 := by rw [eval_G_1 (by omega)]; omega
    have hSG : S_alt (G_alt n) = 36 * (n / 32) + 23 := by
      rw [hG]; exact eval_S_3 (a := 2) (by omega) (by omega) (by omega)
    omega

/-- Theorem (High-v2 Seam Pillar-2 Double-DW Forcing, n ≡ 5, 27 mod 32):
    For EVERY n ≡ 5 or 27 (mod 32) — completely independent of v_2(3n ± 1)! —
    isMinD M n forces:
      (1) G(n) = D,
      (2) S^2(G(n)) = S(G^2(n)) = W unconditionally (via Pillar-2 double_S_L_barrier),
      (3) EITHER S(G(n)) ∈ DW, OR BOTH G(n) ∈ DW AND G^2(n) ∈ DW simultaneously! -/
theorem seam_5_27_forces_double_DW (M : AlthoferModel) {n : Nat}
    (hmod : n % 32 = 5 ∨ n % 32 = 27) (hminD : isMinD M n) :
    M.val (G_alt n) = .D ∧
    M.val (S_alt (S_alt (G_alt n))) = .W ∧
    (isModeDW M (S_alt (G_alt n)) ∨
      (isModeDW M (G_alt n) ∧ isModeDW M (G_alt (G_alt n)))) := by
  have hn : n % 2 = 1 := by omega
  have hge5 : n ≥ 5 := by omega
  have hG_D : M.val (G_alt n) = .D := (minD_forces_G_D_and_S_W M hn (by omega) hminD).2
  have hG_odd : G_alt n % 2 = 1 := G_alt_odd hn
  have hG_ge3 : G_alt n ≥ 3 := by have := lt_G_alt hn (by omega); omega
  have hSG_odd : S_alt (G_alt n) % 2 = 1 := S_alt_odd hG_odd
  have hSG_ge3 : S_alt (G_alt n) ≥ 3 := seam_5_27_SG_ge3 hmod
  have hGG_odd : G_alt (G_alt n) % 2 = 1 := G_alt_odd hG_odd
  have hGG_ge3 : G_alt (G_alt n) ≥ 3 := by have := lt_G_alt hG_odd hG_ge3; omega
  have hss : S_alt (S_alt (G_alt n)) = S_alt (G_alt (G_alt n)) := (G_seam_5_27_pillar2 hmod).2
  have hS2G_odd : S_alt (S_alt (G_alt n)) % 2 = 1 := S_alt_odd hSG_odd
  have hS2G_lt : S_alt (S_alt (G_alt n)) < n := S2_G_alt_lt hn hge5
  have hS2G_neD : M.val (S_alt (S_alt (G_alt n))) ≠ .D := hminD.2 _ hS2G_odd hS2G_lt
  have hS2G_neL : M.val (S_alt (S_alt (G_alt n))) ≠ .L := by
    intro hL
    have hGL : M.val (G_alt n) = .L :=
      double_S_L_barrier M.toGame ⟨hG_odd, hG_ge3⟩ ⟨hSG_odd, hSG_ge3⟩ ⟨hGG_odd, hGG_ge3⟩ hss hL
    rw [hG_D] at hGL; cases hGL
  have hS2G_W : M.val (S_alt (S_alt (G_alt n))) = .W := by
    cases hv : M.val (S_alt (S_alt (G_alt n)))
    · rfl
    · exact absurd hv hS2G_neL
    · exact absurd hv hS2G_neD
  have hSGG_W : M.val (S_alt (G_alt (G_alt n))) = .W := by rw [← hss]; exact hS2G_W
  refine ⟨hG_D, hS2G_W, ?_⟩
  rcases (M.ax_D _ hG_odd hG_ge3).mp hG_D with ⟨hSG_neL, _, hSGD | hGGD⟩
  · exact Or.inl ⟨hSGD, hS2G_W⟩
  · cases hSG : M.val (S_alt (G_alt n))
    · exact Or.inr ⟨⟨hG_D, hSG⟩, ⟨hGGD, hSGG_W⟩⟩
    · exact absurd hSG hSG_neL
    · exact Or.inl ⟨hSG, hS2G_W⟩

/-- Theorem (High-v2 Seam Pillar-1 Diamond Dichotomy, n ≡ 11, 21 mod 32):
    For EVERY n ≡ 11 or 21 (mod 32) — completely independent of v_2(3n ± 1)! —
    isMinD M n forces:
      (1) G(n) = D, and
      (2) EITHER (G(n) ∈ DW ∧ G^2(n) = D ∧ S^2(G(n)) = L)
          OR     (S(G(n)) ∈ DW ∧ S(G^2(n)) = D). -/
theorem seam_11_21_forces_DW_dichotomy (M : AlthoferModel) {n : Nat}
    (hmod : n % 32 = 11 ∨ n % 32 = 21) (hminD : isMinD M n) :
    M.val (G_alt n) = .D ∧
    ((isModeDW M (G_alt n) ∧ M.val (G_alt (G_alt n)) = .D ∧ M.val (S_alt (S_alt (G_alt n))) = .L) ∨
     (isModeDW M (S_alt (G_alt n)) ∧ M.val (S_alt (G_alt (G_alt n))) = .D)) := by
  have hn : n % 2 = 1 := by omega
  have hge5 : n ≥ 5 := by omega
  have hG_D : M.val (G_alt n) = .D := (minD_forces_G_D_and_S_W M hn (by omega) hminD).2
  have hG_odd : G_alt n % 2 = 1 := G_alt_odd hn
  have hG_ge3 : G_alt n ≥ 3 := by have := lt_G_alt hn (by omega); omega
  have hSG_odd : S_alt (G_alt n) % 2 = 1 := S_alt_odd hG_odd
  have hSG_ge3 : S_alt (G_alt n) ≥ 3 := seam_11_21_SG_ge3 hmod
  have hGG_odd : G_alt (G_alt n) % 2 = 1 := G_alt_odd hG_odd
  have hGG_ge3 : G_alt (G_alt n) ≥ 3 := by have := lt_G_alt hG_odd hG_ge3; omega
  have hcomm : S_alt (G_alt (G_alt n)) = G_alt (S_alt (G_alt n)) := (G_seam_11_21_pillar1 hmod).2
  refine ⟨hG_D, ?_⟩
  rcases (M.ax_D _ hG_odd hG_ge3).mp hG_D with ⟨hSG_neL, _, hSGD | hGGD⟩
  · -- S(G(n)) = D => S^2(G(n)) = W (since < n) => G(S(G(n))) = D => S(G^2(n)) = D!
    have hS2G_odd : S_alt (S_alt (G_alt n)) % 2 = 1 := S_alt_odd hSG_odd
    have hS2G_lt : S_alt (S_alt (G_alt n)) < n := S2_G_alt_lt hn hge5
    have hS2G_neD : M.val (S_alt (S_alt (G_alt n))) ≠ .D := hminD.2 _ hS2G_odd hS2G_lt
    rcases (M.ax_D _ hSG_odd hSG_ge3).mp hSGD with ⟨hS2G_neL, _, hS2GD | hGSGD⟩
    · exact absurd hS2GD hS2G_neD
    · have hS2G_W : M.val (S_alt (S_alt (G_alt n))) = .W := by
        cases hv : M.val (S_alt (S_alt (G_alt n)))
        · rfl
        · exact absurd hv hS2G_neL
        · exact absurd hv hS2G_neD
      have hSGG_D : M.val (S_alt (G_alt (G_alt n))) = .D := by rw [hcomm]; exact hGSGD
      exact Or.inr ⟨⟨hSGD, hS2G_W⟩, hSGG_D⟩
  · cases hSG : M.val (S_alt (G_alt n))
    · have hS2G_L : M.val (S_alt (S_alt (G_alt n))) = .L :=
        diamond_DW_S_forces_L M.toGame ⟨hG_odd, hG_ge3⟩ ⟨hSG_odd, hSG_ge3⟩ ⟨hGG_odd, hGG_ge3⟩
          hcomm hG_D hSG
      exact Or.inl ⟨⟨hG_D, hSG⟩, hGGD, hS2G_L⟩
    · exact absurd hSG hSG_neL
    · have hS2G_odd : S_alt (S_alt (G_alt n)) % 2 = 1 := S_alt_odd hSG_odd
      have hS2G_lt : S_alt (S_alt (G_alt n)) < n := S2_G_alt_lt hn hge5
      have hS2G_neD : M.val (S_alt (S_alt (G_alt n))) ≠ .D := hminD.2 _ hS2G_odd hS2G_lt
      rcases (M.ax_D _ hSG_odd hSG_ge3).mp hSG with ⟨hS2G_neL, _, hS2GD | hGSGD⟩
      · exact absurd hS2GD hS2G_neD
      · have hS2G_W : M.val (S_alt (S_alt (G_alt n))) = .W := by
          cases hv : M.val (S_alt (S_alt (G_alt n)))
          · rfl
          · exact absurd hv hS2G_neL
          · exact absurd hv hS2G_neD
        have hSGG_D : M.val (S_alt (G_alt (G_alt n))) = .D := by rw [hcomm]; exact hGSGD
        exact Or.inr ⟨⟨hSG, hS2G_W⟩, hSGG_D⟩

/-- Corollary: On the Pillar-2 half of the High-v2 Seam (n ≡ 5, 27 mod 32),
    unconditional Pure-DW on S(G(n)) and G^2(n) alone excludes n from being min(D)! -/
theorem seam_5_27_not_minD_of_pureDW_SG_GG (M : AlthoferModel) {n : Nat}
    (hmod : n % 32 = 5 ∨ n % 32 = 27)
    (hpSG : M.val (S_alt (G_alt n)) = .D → M.val (S_alt (S_alt (G_alt n))) = .D)
    (hpGG : M.val (G_alt (G_alt n)) = .D → M.val (S_alt (G_alt (G_alt n))) = .D) :
    ¬ isMinD M n := by
  intro hminD
  rcases (seam_5_27_forces_double_DW M hmod hminD).2.2 with ⟨hD, hW⟩ | ⟨_, ⟨hD, hW⟩⟩
  · have := hpSG hD; rw [this] at hW; cases hW
  · have := hpGG hD; rw [this] at hW; cases hW

/-- Corollary: For ALL odd n ≥ 5 (including 100% of the High-v2 Seam regardless of v_2(3n ± 1)),
    unconditional Pure-DW on G(n) and S(G(n)) excludes n from being min(D)! -/
theorem not_minD_of_pureDW_G_SG (M : AlthoferModel) {n : Nat}
    (hn : n % 2 = 1) (hge : n ≥ 5)
    (hpG : M.val (G_alt n) = .D → M.val (S_alt (G_alt n)) = .D)
    (hpSG : M.val (S_alt (G_alt n)) = .D → M.val (S_alt (S_alt (G_alt n))) = .D) :
    ¬ isMinD M n := by
  intro hminD
  rcases minD_forces_G_or_SG_DW M hn hge hminD with ⟨hD, hW⟩ | ⟨hD, hW⟩
  · have := hpG hD; rw [this] at hW; cases hW
  · have := hpSG hD; rw [this] at hW; cases hW

end AlthoferSeam

#print axioms AlthoferSeam.S2_G_alt_lt
#print axioms AlthoferSeam.minD_forces_G_or_SG_DW
#print axioms AlthoferSeam.G_seam_5_27_pillar2
#print axioms AlthoferSeam.G_seam_11_21_pillar1
#print axioms AlthoferSeam.G_seam_escapes_seam
#print axioms AlthoferSeam.G2_seam_11_21_escapes_seam
#print axioms AlthoferSeam.G2_seam_reentry_iff
#print axioms AlthoferSeam.seam_5_27_forces_double_DW
#print axioms AlthoferSeam.seam_11_21_forces_DW_dichotomy
#print axioms AlthoferSeam.seam_5_27_not_minD_of_pureDW_SG_GG
#print axioms AlthoferSeam.not_minD_of_pureDW_G_SG
