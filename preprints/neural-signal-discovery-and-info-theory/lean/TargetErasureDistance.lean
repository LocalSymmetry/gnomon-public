/-
Copyright (c) 2026 Vör / Gnomon Project. All rights reserved.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Vor.Gnomon.GraphCutContrast

/-!
# Target Erasure Distance and Graph-Cut Specialization

Formalizes Theorems `P.1`, `P.2`, and `P.3` from the Gnomon construction suite:
- `supp`, `suppSize`, `targetErasureDist`, `restrictRows`: Support size of measurement vectors,
  minimum target-sensitive support `d_ℓ(A)`, and deletion of a row subset `S`.
- `P.1` (`erasure_survival_ker`, `erasure_survival_recoverable`, `erasure_survival_of_dist`):
  If every target-sensitive `v` (`∑ i, ℓ i * v i ≠ 0`) has `suppSize (A v) ≥ d`, then for
  every deleted row set `S` with `S.card < d`, `ℓ` remains recoverable from the surviving rows
  `E \ S` (`ℓ ∈ range (A_{E\S})ᵀ`).
- `P.2` (`deletion_decrement_lower_bound`, `deletion_decrement_exact`):
  Deleting row set `S` reduces `d_ℓ(A)` by at most `S.card`, with exact equality
  `d_ℓ(A_{E\S}) = d_ℓ(A) - S.card` whenever `S ⊆ supp (A v*)` for a minimizer `v*`.
- `P.3` (`suppSize_incidence_ge_of_cut_bound`, `suppSize_incidence_indicator_eq_cutSize`,
  `targetErasureDist_incidence_eq_minCut`):
  For the graph incidence operator `B` and two-node contrast `ℓ = e_a - e_b` (`a ≠ b`),
  `d_{e_a - e_b}(B) = λ_G(a, b)` (exact minimum `(a, b)`-cut).
-/

namespace Vor.Gnomon.TargetErasureDistance

open scoped BigOperators
open Vor.Gnomon.GraphCutContrast

section SupportDefs

open Classical in
/-- Support finset of a measurement vector `y : E → ℝ`. -/
noncomputable def supp {E : Type*} [Fintype E] (y : E → ℝ) : Finset E :=
  Finset.univ.filter fun e ↦ y e ≠ 0

/-- Support size (Hamming weight) `|supp(y)|` of a measurement vector `y : E → ℝ`. -/
noncomputable def suppSize {E : Type*} [Fintype E] (y : E → ℝ) : ℕ :=
  (supp y).card

lemma mem_supp_iff {E : Type*} [Fintype E] (y : E → ℝ) (e : E) : e ∈ supp y ↔ y e ≠ 0 := by
  simp [supp]

/-- Target erasure distance `d_ℓ(A) = min { |supp(A v)| : ∑ i, ℓ i * v i ≠ 0 }`. -/
noncomputable def targetErasureDist {V E : Type*} [Fintype V] [Fintype E]
    (A : (V → ℝ) →ₗ[ℝ] (E → ℝ)) (ℓ : V → ℝ) : ℕ :=
  sInf {k : ℕ | ∃ v : V → ℝ, (∑ i : V, ℓ i * v i ≠ 0) ∧ suppSize (A v) = k}

/-- Operator obtained by deleting measurement rows in `S` (restricting to `E \ S`). -/
def restrictRows {V E : Type*} (A : (V → ℝ) →ₗ[ℝ] (E → ℝ)) (S : Finset E) :
    (V → ℝ) →ₗ[ℝ] ({e : E // e ∉ S} → ℝ) where
  toFun v e := A v e.1
  map_add' v₁ v₂ := by
    ext e
    simp [map_add]
  map_smul' r v := by
    ext e
    simp [map_smul]

lemma suppSize_restrictRows {V E : Type*} [Fintype E] [DecidableEq E]
    (A : (V → ℝ) →ₗ[ℝ] (E → ℝ)) (S : Finset E) (v : V → ℝ) :
    suppSize (restrictRows A S v) = (supp (A v) \ S).card := by
  unfold suppSize
  refine Finset.card_bij (fun (e : {e : E // e ∉ S}) _ ↦ e.1) ?_ ?_ ?_
  · intro e he
    rw [mem_supp_iff] at he
    rw [Finset.mem_sdiff, mem_supp_iff]
    exact ⟨he, e.2⟩
  · intro e₁ _ e₂ _ h
    exact Subtype.ext h
  · intro e he
    rw [Finset.mem_sdiff, mem_supp_iff] at he
    exact ⟨⟨e, he.2⟩, by rw [mem_supp_iff]; exact he.1, rfl⟩

lemma exists_nonzero_dot_of_ne_zero {V : Type*} [Fintype V] {ℓ : V → ℝ} (hℓ : ℓ ≠ 0) :
    ∃ v : V → ℝ, ∑ i : V, ℓ i * v i ≠ 0 := by
  have hne : ∃ i₀ : V, ℓ i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hℓ (funext hall)
  rcases hne with ⟨i₀, hi₀⟩
  refine ⟨ℓ, ne_of_gt ?_⟩
  exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (ℓ i))
    ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩

lemma targetSet_nonempty_of_ne_zero {V E : Type*} [Fintype V] [Fintype E]
    (A : (V → ℝ) →ₗ[ℝ] (E → ℝ)) {ℓ : V → ℝ} (hℓ : ℓ ≠ 0) :
    {k : ℕ | ∃ v : V → ℝ, (∑ i : V, ℓ i * v i ≠ 0) ∧ suppSize (A v) = k}.Nonempty := by
  rcases exists_nonzero_dot_of_ne_zero hℓ with ⟨v, hv⟩
  exact ⟨suppSize (A v), v, hv, rfl⟩

lemma targetErasureDist_le {V E : Type*} [Fintype V] [Fintype E]
    (A : (V → ℝ) →ₗ[ℝ] (E → ℝ)) (ℓ v : V → ℝ)
    (hv : ∑ i : V, ℓ i * v i ≠ 0) :
    targetErasureDist A ℓ ≤ suppSize (A v) :=
  Nat.sInf_le ⟨v, hv, rfl⟩

lemma exists_attaining_targetErasureDist {V E : Type*} [Fintype V] [Fintype E]
    (A : (V → ℝ) →ₗ[ℝ] (E → ℝ)) {ℓ : V → ℝ} (hℓ : ℓ ≠ 0) :
    ∃ v : V → ℝ, (∑ i : V, ℓ i * v i ≠ 0) ∧ suppSize (A v) = targetErasureDist A ℓ :=
  Nat.sInf_mem (targetSet_nonempty_of_ne_zero A hℓ)

lemma targetErasureDist_zero {V E : Type*} [Fintype V] [Fintype E]
    (A : (V → ℝ) →ₗ[ℝ] (E → ℝ)) :
    targetErasureDist A 0 = 0 := by
  simp [targetErasureDist]

end SupportDefs

section ErasureDistance

/-- Theorem `P.1` (Kernel part): If every target-sensitive vector `v` satisfies
`suppSize (A v) ≥ d`, then for any erased row set `S` with `S.card < d`, vanishing on
surviving rows `E \ S` forces `∑ i, ℓ i * v i = 0`. -/
theorem erasure_survival_ker {V E : Type*} [Fintype V] [Fintype E]
    (A : (V → ℝ) →ₗ[ℝ] (E → ℝ)) (ℓ : V → ℝ) (d : ℕ)
    (hd : ∀ v : V → ℝ, (∑ i : V, ℓ i * v i ≠ 0) → d ≤ suppSize (A v))
    (S : Finset E) (hS : S.card < d) :
    ∀ v : V → ℝ, (∀ e ∉ S, A v e = 0) → ∑ i : V, ℓ i * v i = 0 := by
  intro v hv
  by_contra hne
  have hsub : supp (A v) ⊆ S := by
    intro e he
    rw [mem_supp_iff] at he
    by_contra heS
    exact he (hv e heS)
  have hcard : suppSize (A v) ≤ S.card := Finset.card_le_card hsub
  have hge := hd v hne
  omega

/-- Theorem `P.1` (Exact Erasure Survival Theorem):
If every target-sensitive vector `v` satisfies `suppSize (A v) ≥ d`, then for EVERY deleted
row subset `S` with `S.card < d`, `ℓ` remains linearly recoverable from the surviving rows
`E \ S`, i.e., `ℓ ∈ range (A_{E\S})ᵀ`. -/
theorem erasure_survival_recoverable {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (A : (V → ℝ) →ₗ[ℝ] (E → ℝ)) (ℓ : V → ℝ) (d : ℕ)
    (hd : ∀ v : V → ℝ, (∑ i : V, ℓ i * v i ≠ 0) → d ≤ suppSize (A v))
    (S : Finset E) (hS : S.card < d) :
    ℓ ∈ LinearMap.range (adjointOp (restrictRows A S)) := by
  rw [mem_range_adjointOp_iff_ortho_ker]
  intro v hv
  refine erasure_survival_ker A ℓ d hd S hS v ?_
  intro e heS
  have he := congrFun hv ⟨e, heS⟩
  simpa [restrictRows] using he

/-- Corollary of `P.1` stated directly in terms of `targetErasureDist A ℓ`:
any deletion of fewer than `targetErasureDist A ℓ` rows preserves exact recoverability. -/
theorem erasure_survival_of_dist {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (A : (V → ℝ) →ₗ[ℝ] (E → ℝ)) (ℓ : V → ℝ)
    (S : Finset E) (hS : S.card < targetErasureDist A ℓ) :
    ℓ ∈ LinearMap.range (adjointOp (restrictRows A S)) :=
  erasure_survival_recoverable A ℓ (targetErasureDist A ℓ)
    (fun v hv ↦ targetErasureDist_le A ℓ v hv) S hS

/-- Predicate form of `P.2`: deleting `S` lowers any uniform support lower bound `d` by
at most `S.card`. -/
theorem deletion_decrement_of_bound {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
    (A : (V → ℝ) →ₗ[ℝ] (E → ℝ)) (ℓ : V → ℝ) (d : ℕ)
    (hd : ∀ v : V → ℝ, (∑ i : V, ℓ i * v i ≠ 0) → d ≤ suppSize (A v))
    (S : Finset E) :
    ∀ v : V → ℝ, (∑ i : V, ℓ i * v i ≠ 0) → d - S.card ≤ suppSize (restrictRows A S v) := by
  intro v hv
  rw [suppSize_restrictRows]
  have hge := hd v hv
  have hsub : supp (A v) ⊆ (supp (A v) \ S) ∪ S := by
    intro e he
    by_cases heS : e ∈ S
    · exact Finset.mem_union_right _ heS
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he, heS⟩)
  have hcard : (supp (A v)).card ≤ (supp (A v) \ S).card + S.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  unfold suppSize at hge
  omega

/-- Theorem `P.2` (Deletion Decrement Lower Bound):
Deleting row subset `S` decreases `targetErasureDist` by at most `S.card`. -/
theorem deletion_decrement_lower_bound {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
    (A : (V → ℝ) →ₗ[ℝ] (E → ℝ)) (ℓ : V → ℝ)
    (S : Finset E) :
    targetErasureDist A ℓ - S.card ≤ targetErasureDist (restrictRows A S) ℓ := by
  by_cases hℓ : ℓ = 0
  · subst hℓ
    simp [targetErasureDist_zero]
  · obtain ⟨v, hv, hmin⟩ := exists_attaining_targetErasureDist (restrictRows A S) hℓ
    have hbound := deletion_decrement_of_bound A ℓ (targetErasureDist A ℓ)
      (fun u hu ↦ targetErasureDist_le A ℓ u hu) S v hv
    omega

/-- Theorem `P.2` (Exact Deletion Decrement on Attaining Support):
If `vStar` attains the minimum support `targetErasureDist A ℓ` and `S ⊆ supp (A vStar)`,
then deleting `S` decreases `targetErasureDist` by EXACTLY `S.card`. -/
theorem deletion_decrement_exact {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
    (A : (V → ℝ) →ₗ[ℝ] (E → ℝ)) (ℓ : V → ℝ)
    (vStar : V → ℝ)
    (hdot : ∑ i : V, ℓ i * vStar i ≠ 0)
    (hattain : suppSize (A vStar) = targetErasureDist A ℓ)
    (S : Finset E) (hS : S ⊆ supp (A vStar)) :
    targetErasureDist (restrictRows A S) ℓ = targetErasureDist A ℓ - S.card := by
  apply le_antisymm
  · have hle := targetErasureDist_le (restrictRows A S) ℓ vStar hdot
    rw [suppSize_restrictRows, Finset.card_sdiff_of_subset hS] at hle
    unfold suppSize at hattain
    omega
  · exact deletion_decrement_lower_bound A ℓ S

end ErasureDistance

section GraphCutSpecialization

/-- Two-node contrast vector `e_a - e_b : V → ℝ`. -/
def contrast {V : Type*} [DecidableEq V] (a b : V) : V → ℝ :=
  Pi.single a (1 : ℝ) - Pi.single b (1 : ℝ)

lemma sum_contrast_mul {V : Type*} [Fintype V] [DecidableEq V] (a b : V) (x : V → ℝ) :
    ∑ v : V, contrast a b v * x v = x a - x b := by
  have hpt : ∀ v : V, contrast a b v * x v =
      (Pi.single a (1 : ℝ) : V → ℝ) v * x v - (Pi.single b (1 : ℝ) : V → ℝ) v * x v := by
    intro v
    dsimp [contrast]
    ring
  simp_rw [hpt, Finset.sum_sub_distrib, Pi.single_apply]
  simp

lemma contrast_ne_zero_of_ne {V : Type*} [DecidableEq V] {a b : V} (hab : a ≠ b) :
    contrast a b ≠ 0 := by
  intro h
  have ha := congrFun h a
  simp [contrast, hab] at ha

/-- Edges crossing the vertex cut `(S, V \ S)`. -/
def cutEdges {V E : Type*} [DecidableEq V] [Fintype E]
    (src dst : E → V) (S : Finset V) : Finset E :=
  Finset.univ.filter fun e ↦ (src e ∈ S ∧ dst e ∉ S) ∨ (src e ∉ S ∧ dst e ∈ S)

/-- Cut capacity (number of edges crossing `S`). -/
def cutSize {V E : Type*} [DecidableEq V] [Fintype E]
    (src dst : E → V) (S : Finset V) : ℕ :=
  (cutEdges src dst S).card

/-- Minimum `(a, b)`-edge cut `λ_G(a, b)`. -/
noncomputable def minCut {V E : Type*} [DecidableEq V] [Fintype E]
    (src dst : E → V) (a b : V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, a ∈ S ∧ b ∉ S ∧ cutSize src dst S = k}

lemma minCut_set_nonempty {V E : Type*} [DecidableEq V] [Fintype E]
    (src dst : E → V) {a b : V} (hab : a ≠ b) :
    {k : ℕ | ∃ S : Finset V, a ∈ S ∧ b ∉ S ∧ cutSize src dst S = k}.Nonempty :=
  ⟨cutSize src dst {a}, {a}, Finset.mem_singleton_self a,
    by simp [hab.symm], rfl⟩

lemma minCut_le_cutSize {V E : Type*} [DecidableEq V] [Fintype E]
    (src dst : E → V) {a b : V} {S : Finset V}
    (ha : a ∈ S) (hb : b ∉ S) :
    minCut src dst a b ≤ cutSize src dst S :=
  Nat.sInf_le ⟨S, ha, hb, rfl⟩

/-- Theorem `P.3` (Threshold Lower Bound):
If every `(a, b)`-cut has at least `k` crossing edges, then every potential `x : V → ℝ`
with `x a ≠ x b` has at least `k` nonzero edge differences (`suppSize (B x) ≥ k`). -/
theorem suppSize_incidence_ge_of_cut_bound {V E : Type*} [Finite V] [DecidableEq V] [Fintype E]
    (src dst : E → V) (a b : V) (k : ℕ)
    (hcut : ∀ S : Finset V, a ∈ S → b ∉ S → k ≤ cutSize src dst S)
    (x : V → ℝ) (hx : x a ≠ x b) :
    k ≤ suppSize (incidence src dst x) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · let S : Finset V := Finset.univ.filter fun v ↦ x v < x b
    have ha : a ∈ S := by simp [S, hlt]
    have hb : b ∉ S := by simp [S]
    have hsub : cutEdges src dst S ⊆ supp (incidence src dst x) := by
      intro e he
      rw [mem_supp_iff]
      simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, S] at he
      dsimp [incidence]
      rcases he with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> linarith
    exact (hcut S ha hb).trans (Finset.card_le_card hsub)
  · let S : Finset V := Finset.univ.filter fun v ↦ x a ≤ x v
    have ha : a ∈ S := by simp [S]
    have hb : b ∉ S := by simp [S, hgt]
    have hsub : cutEdges src dst S ⊆ supp (incidence src dst x) := by
      intro e he
      rw [mem_supp_iff]
      simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, S] at he
      dsimp [incidence]
      rcases he with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> linarith
    exact (hcut S ha hb).trans (Finset.card_le_card hsub)

/-- Indicator potentials `1_S` attain exact support equal to `cutSize src dst S`. -/
theorem suppSize_incidence_indicator_eq_cutSize {V E : Type*} [DecidableEq V] [Fintype E]
    (src dst : E → V) (S : Finset V) :
    suppSize (incidence src dst (fun v ↦ if v ∈ S then (1 : ℝ) else 0)) = cutSize src dst S := by
  unfold suppSize cutSize
  congr 1
  ext e
  simp only [supp, cutEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  dsimp [incidence]
  by_cases hs : src e ∈ S <;> by_cases hd : dst e ∈ S <;> simp [hs, hd]

/-- Theorem `P.3` (Graph Cut Specialization — Exact Equality):
For the graph incidence operator `B` and contrast `e_a - e_b` (`a ≠ b`),
the target erasure distance equals the exact minimum `(a, b)`-edge cut `λ_G(a, b)`. -/
theorem targetErasureDist_incidence_eq_minCut {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src dst : E → V) {a b : V} (hab : a ≠ b) :
    targetErasureDist (incidence src dst) (contrast a b) = minCut src dst a b := by
  apply le_antisymm
  · obtain ⟨S, ha, hb, hS⟩ := Nat.sInf_mem (minCut_set_nonempty src dst hab)
    let xS : V → ℝ := fun v ↦ if v ∈ S then 1 else 0
    have hdot : ∑ v : V, contrast a b v * xS v ≠ 0 := by
      rw [sum_contrast_mul]
      simp [xS, ha, hb]
    have hle := targetErasureDist_le (incidence src dst) (contrast a b) xS hdot
    rw [suppSize_incidence_indicator_eq_cutSize, hS] at hle
    exact hle
  · obtain ⟨x, hx, hmin⟩ :=
      exists_attaining_targetErasureDist (incidence src dst) (contrast_ne_zero_of_ne hab)
    rw [sum_contrast_mul] at hx
    have hne : x a ≠ x b := sub_ne_zero.mp hx
    have hge := suppSize_incidence_ge_of_cut_bound src dst a b (minCut src dst a b)
      (fun S ha hb ↦ minCut_le_cutSize src dst ha hb) x hne
    omega

end GraphCutSpecialization

end Vor.Gnomon.TargetErasureDistance
