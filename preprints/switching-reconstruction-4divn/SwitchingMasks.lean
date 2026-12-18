import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Switching Reconstruction — Masked Deletion Algebra on the Middle Slice (`Masks.md` §§1–3)

Machine-verified Lean 4.33.0 formalization of:
1. Graded Boolean hypercube operators `downOp` ($D$), `upOp` ($U = D^*$),
   single-coordinate deletion `delCoord` ($D_i$), and coordinate sign multiplier `signOp` ($Z_i$).
2. Exact operator identities on the full graded space:
   - `upOp_adjoint` : $\langle D f, g \rangle = \langle f, U g \rangle$
   - `comm_down_sign` : $[D, Z_i] = 2 D_i$
   - `comm_up_del` : $[U, D_i] = Z_i$
   - `comm_down_up` : $(DU - UD) f(S) = (|\alpha| - 2|S|) f(S)$
   - `normSq_up_sub_down` : $\|Uf\|^2 - \|Df\|^2 = \sum_S (|\alpha| - 2|S|) f(S)^2$
   - Middle-slice commutation (`comm_down_up_middle`) and kernel equality (`ker_down_eq_ker_up_middle`),
     plus injectivity of $U$ below the middle (`up_injective_below_middle`) and $D$ above (`down_injective_above_middle`).
3. **Exact Mask Gain Theorem** (`mask_gain_operator`, `mask_gain_normSq`, `mask_gain_inner`):
   For $h \in \ker D$ supported on the middle slice $|S|=r$ ($|\alpha|=2r$) and any additive sign mask
   $g = \sum_i \lambda_i Z_i$:
   $$D(g h) = 2 \sum_i \lambda_i D_i h, \qquad U(D(g h)) = 2(g h), \qquad \|D(g h)\|^2 = 2\|g h\|^2,$$
   together with polarization $\langle D(g_0 h), D(g_1 h) \rangle = 2\langle g_0 h, g_1 h \rangle$,
   single-coordinate gain $\|D(Z_i h)\|^2 = 2\|h\|^2$, binary-occupancy gain $\|D(B_i h)\|^2 = \frac{1}{2}\|h\|^2$,
   and the block-variance identity $\|D(Z_B h)\|^2 = 2\|Z_B h\|^2$.
4. **Odd-Orbit / Anti-Invariant Collapse & Middle-Trade Complementation / Support Theorems**:
   - `antiInvariant_vanishes_of_odd_period`
   - `odd_card_no_balanced_pm1_int` / `odd_card_no_balanced_pm1_real`
   - `odd_block_kills_mask_kernel`
   - `lower_containment_sum_eq_zero`
   - `intersection_fiber_sum` : $\sum_{S \cap A = I} f(S) = (-1)^{r - |I|} f(A)$
   - `complementation_sign_middle` : $f(A^c) = (-1)^r f(A)$
   - `collision_forces_odd_r` : $f(A) \neq 0 \land f(A^c) = -f(A) \implies \operatorname{Odd}(r)$
   - `support_card_ge_two_pow` : $|\operatorname{supp}(f)| \ge 2^r$ for any nonzero middle trade $f$.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace SwitchingMasks

section GradedOperators

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Sign of subset `S` at coordinate `i`: `+1` if `i ∈ S`, `-1` if `i ∉ S`. -/
def signVal (i : α) (S : Finset α) : ℝ :=
  if i ∈ S then 1 else -1

/-- Counting inner product on the graded space `Finset α → ℝ`. -/
def innerProd (f g : Finset α → ℝ) : ℝ :=
  ∑ S : Finset α, f S * g S

/-- Squared Euclidean norm on `Finset α → ℝ`. -/
def normSq (f : Finset α → ℝ) : ℝ :=
  innerProd f f

/-- Predicate that `f` is supported on `k`-element subsets of `α`. -/
def SupportedOn (k : ℕ) (f : Finset α → ℝ) : Prop :=
  ∀ S : Finset α, S.card ≠ k → f S = 0

/-- Down operator `D`: `(D f) S = ∑_{i ∉ S} f (insert i S)`. -/
def downOp (f : Finset α → ℝ) (S : Finset α) : ℝ :=
  ∑ i : α, if i ∉ S then f (insert i S) else 0

/-- Up operator `U = D*`: `(U f) S = ∑_{i ∈ S} f (S.erase i)`. -/
def upOp (f : Finset α → ℝ) (S : Finset α) : ℝ :=
  ∑ i : α, if i ∈ S then f (S.erase i) else 0

/-- Single-coordinate deletion `D_i`: removes `i` (dual: inserts `i` when `i ∉ S`). -/
def delCoord (i : α) (f : Finset α → ℝ) (S : Finset α) : ℝ :=
  if i ∉ S then f (insert i S) else 0

/-- Coordinate sign multiplier `Z_i`: multiplies by `signVal i S`. -/
def signOp (i : α) (f : Finset α → ℝ) (S : Finset α) : ℝ :=
  signVal i S * f S

/-- Additive sign mask operator `g = ∑_i λ_i Z_i`. -/
def maskOp (lam : α → ℝ) (f : Finset α → ℝ) (S : Finset α) : ℝ :=
  (∑ i : α, lam i * signVal i S) * f S

/-- Binary occupancy mask `(1 + Z_i) / 2`: indicator of `i ∈ S`. -/
def occOp (i : α) (f : Finset α → ℝ) (S : Finset α) : ℝ :=
  (if i ∈ S then 1 else 0) * f S

/-- Block sign sum mask `Z_B = ∑_{i ∈ B} Z_i`. -/
def blockMaskOp (B : Finset α) (f : Finset α → ℝ) (S : Finset α) : ℝ :=
  maskOp (fun i => if i ∈ B then 1 else 0) f S

lemma downOp_eq_sum_delCoord (f : Finset α → ℝ) (S : Finset α) :
    downOp f S = ∑ i : α, delCoord i f S := rfl

lemma maskOp_eq_sum_signOp (lam : α → ℝ) (f : Finset α → ℝ) (S : Finset α) :
    maskOp lam f S = ∑ i : α, lam i * signOp i f S := by
  simp only [maskOp, signOp, Finset.sum_mul, mul_assoc]

omit [Fintype α] in
lemma signVal_sq (i : α) (S : Finset α) :
    signVal i S * signVal i S = 1 := by
  unfold signVal
  split_ifs <;> norm_num

lemma normSq_signOp (i : α) (f : Finset α → ℝ) :
    normSq (signOp i f) = normSq f := by
  unfold normSq innerProd signOp
  refine Finset.sum_congr rfl fun S _ => ?_
  calc
    (signVal i S * f S) * (signVal i S * f S)
        = (signVal i S * signVal i S) * (f S * f S) := by ring
    _ = 1 * (f S * f S) := by rw [signVal_sq]
    _ = f S * f S := one_mul _

omit [DecidableEq α] in
lemma normSq_eq_zero_iff (f : Finset α → ℝ) :
    normSq f = 0 ↔ f = 0 := by
  constructor
  · intro h
    funext S
    have hnonneg : ∀ T ∈ (Finset.univ : Finset (Finset α)), (0 : ℝ) ≤ f T * f T :=
      fun T _ => mul_self_nonneg (f T)
    have hS : f S * f S = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h S (Finset.mem_univ S)
    exact mul_self_eq_zero.mp hS
  · rintro rfl
    simp [normSq, innerProd]

/-- `U` is the exact adjoint of `D` on the full graded space `Finset α → ℝ`. -/
theorem upOp_adjoint (f g : Finset α → ℝ) :
    innerProd (downOp f) g = innerProd f (upOp g) := by
  unfold innerProd downOp upOp
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_bij (fun R _ => if i ∉ R then insert i R else R.erase i) ?_ ?_ ?_ ?_
  · intro R _; exact Finset.mem_univ _
  · intro R₁ _ R₂ _ h
    by_cases h₁ : i ∉ R₁ <;> by_cases h₂ : i ∉ R₂
    · simp [h₁, h₂] at h
      have h1' : (insert i R₁).erase i = R₁ := Finset.erase_insert h₁
      have h2' : (insert i R₂).erase i = R₂ := Finset.erase_insert h₂
      rw [← h1', ← h2', h]
    · simp [h₁, h₂] at h
      have hmem : i ∈ insert i R₁ := Finset.mem_insert_self i R₁
      rw [h] at hmem
      exact False.elim (Finset.notMem_erase i R₂ hmem)
    · simp [h₁, h₂] at h
      have hmem : i ∈ insert i R₂ := Finset.mem_insert_self i R₂
      rw [← h] at hmem
      exact False.elim (Finset.notMem_erase i R₁ hmem)
    · simp [h₁, h₂] at h
      push Not at h₁ h₂
      have h1' : insert i (R₁.erase i) = R₁ := Finset.insert_erase h₁
      have h2' : insert i (R₂.erase i) = R₂ := Finset.insert_erase h₂
      rw [← h1', ← h2', h]
  · intro S _
    by_cases hS : i ∈ S
    · refine ⟨S.erase i, Finset.mem_univ _, ?_⟩
      simp [Finset.insert_erase hS]
    · refine ⟨insert i S, Finset.mem_univ _, ?_⟩
      simp [Finset.erase_insert hS]
  · intro R _
    by_cases hR : i ∉ R
    · simp [hR, Finset.erase_insert hR]
    · push Not at hR
      simp [hR]

/-- Commutator identity `[D, Z_i] = 2 D_i` on the full graded space. -/
theorem comm_down_sign (i : α) (f : Finset α → ℝ) (S : Finset α) :
    downOp (signOp i f) S - signOp i (downOp f) S = 2 * delCoord i f S := by
  unfold downOp signOp delCoord
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ j : α,
      (if j ∉ S then signVal i (insert j S) * f (insert j S) else 0) -
      signVal i S * (if j ∉ S then f (insert j S) else 0) =
      if j = i then (if i ∉ S then 2 * f (insert i S) else 0) else 0 := by
    intro j
    by_cases hji : j = i
    · subst hji
      by_cases hi : j ∉ S
      · simp [hi, signVal]
        ring
      · simp [hi]
    · by_cases hj : j ∉ S
      · have hiff : i ∈ insert j S ↔ i ∈ S := by
          simp [Finset.mem_insert, Ne.symm hji]
        simp only [hj, not_false_eq_true, ↓reduceIte, hji]
        unfold signVal
        simp only [hiff]
        ring
      · simp [hj, hji]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  split_ifs <;> ring

/-- Commutator identity `[U, D_i] = Z_i` on the full graded space. -/
theorem comm_up_del (i : α) (f : Finset α → ℝ) (S : Finset α) :
    upOp (delCoord i f) S - delCoord i (upOp f) S = signOp i f S := by
  unfold upOp delCoord signOp signVal
  by_cases hi : i ∈ S
  · simp [hi]
  · simp only [hi, not_false_eq_true, ↓reduceIte, neg_mul, one_mul]
    have htermL : ∀ j : α,
        (if j ∈ S then if i ∉ S.erase j then f (insert i (S.erase j)) else 0 else 0) =
        if j ∈ S then f (insert i (S.erase j)) else 0 := by
      intro j
      by_cases hj : j ∈ S
      · have hni : i ∉ S.erase j := fun h => hi (Finset.mem_of_mem_erase h)
        simp [hj, hni]
      · simp [hj]
    simp_rw [htermL]
    have htermR : ∀ j : α,
        (if j ∈ insert i S then f ((insert i S).erase j) else 0) =
        (if j = i then f S else 0) + (if j ∈ S then f (insert i (S.erase j)) else 0) := by
      intro j
      by_cases hji : j = i
      · subst hji
        simp [hi, Finset.erase_insert hi]
      · by_cases hj : j ∈ S
        · have hjins : j ∈ insert i S := Finset.mem_insert_of_mem hj
          have herase : (insert i S).erase j = insert i (S.erase j) :=
            Finset.erase_insert_of_ne (Ne.symm hji)
          simp [hji, hj, hjins, herase]
        · have hjins : j ∉ insert i S := by simp [Finset.mem_insert, hji, hj]
          simp [hji, hj, hjins]
    simp_rw [htermR]
    rw [Finset.sum_add_distrib]
    simp

/-- Sum of coordinate signs at `S` equals `2|S| - |α|`. -/
lemma sum_signVal (S : Finset α) :
    (∑ i : α, signVal i S) = 2 * (S.card : ℝ) - (Fintype.card α : ℝ) := by
  unfold signVal
  have h1 : ∀ i : α, (if i ∈ S then (1 : ℝ) else -1) = (if i ∈ S then 2 else 0) - 1 := by
    intro i; split_ifs <;> norm_num
  simp_rw [h1]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, mul_one]
  ring

/-- Fundamental graded commutator `(D U - U D) f S = (|α| - 2|S|) f S`. -/
theorem comm_down_up (f : Finset α → ℝ) (S : Finset α) :
    downOp (upOp f) S - upOp (downOp f) S =
      ((Fintype.card α : ℝ) - 2 * (S.card : ℝ)) * f S := by
  have hsum :
      ∑ i : α, (upOp (delCoord i f) S - delCoord i (upOp f) S) =
      ∑ i : α, signOp i f S :=
    Finset.sum_congr rfl fun i _ => comm_up_del i f S
  rw [Finset.sum_sub_distrib] at hsum
  have hL1 : ∑ i : α, upOp (delCoord i f) S = upOp (downOp f) S := by
    unfold upOp downOp
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ S
    · simp [hj, delCoord]
    · simp [hj]
  have hL2 : ∑ i : α, delCoord i (upOp f) S = downOp (upOp f) S := rfl
  have hR : ∑ i : α, signOp i f S = (2 * (S.card : ℝ) - (Fintype.card α : ℝ)) * f S := by
    unfold signOp
    rw [← Finset.sum_mul, sum_signVal]
  rw [hL1, hL2, hR] at hsum
  linarith

/-- Energy difference identity `‖U f‖² - ‖D f‖² = ∑_S (|α| - 2|S|) f(S)²`. -/
theorem normSq_up_sub_down (f : Finset α → ℝ) :
    normSq (upOp f) - normSq (downOp f) =
      ∑ S : Finset α, ((Fintype.card α : ℝ) - 2 * (S.card : ℝ)) * (f S * f S) := by
  have h1 : normSq (upOp f) = innerProd (downOp (upOp f)) f := by
    unfold normSq
    exact (upOp_adjoint (upOp f) f).symm
  have h2 : normSq (downOp f) = innerProd (upOp (downOp f)) f := by
    unfold normSq
    have hcomm : innerProd (downOp f) (downOp f) = innerProd f (upOp (downOp f)) :=
      upOp_adjoint f (downOp f)
    rw [hcomm]
    unfold innerProd
    refine Finset.sum_congr rfl fun S _ => mul_comm _ _
  rw [h1, h2]
  unfold innerProd
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  calc
    downOp (upOp f) S * f S - upOp (downOp f) S * f S
        = (downOp (upOp f) S - upOp (downOp f) S) * f S := by ring
    _ = ((Fintype.card α : ℝ) - 2 * (S.card : ℝ)) * f S * f S := by rw [comm_down_up]
    _ = ((Fintype.card α : ℝ) - 2 * (S.card : ℝ)) * (f S * f S) := by ring

/-- Below the middle slice (`2s < |α|`), `U` is injective (`Masks.md` §2). -/
theorem up_injective_below_middle {s : ℕ} (hs : 2 * s < Fintype.card α)
    {f : Finset α → ℝ} (hsupp : SupportedOn s f) (hU : upOp f = 0) :
    f = 0 := by
  have hE := normSq_up_sub_down f
  rw [hU] at hE
  have hU0 : normSq (0 : Finset α → ℝ) = 0 := by simp [normSq, innerProd]
  rw [hU0, zero_sub] at hE
  have hRHS :
      ∑ S : Finset α, ((Fintype.card α : ℝ) - 2 * (S.card : ℝ)) * (f S * f S) =
      ((Fintype.card α : ℝ) - 2 * (s : ℝ)) * normSq f := by
    unfold normSq innerProd
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hcard : S.card = s
    · rw [hcard]
    · simp [hsupp S hcard]
  rw [hRHS] at hE
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) - 2 * (s : ℝ) := by
    have : (2 * s : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast hs
    linarith
  have hDnn : (0 : ℝ) ≤ normSq (downOp f) :=
    Finset.sum_nonneg fun S _ => mul_self_nonneg _
  have hfnn : (0 : ℝ) ≤ normSq f :=
    Finset.sum_nonneg fun S _ => mul_self_nonneg _
  have hfn0 : normSq f = 0 := by nlinarith
  exact (normSq_eq_zero_iff f).mp hfn0

/-- Above the middle slice (`2s > |α|`), `D` is injective (`Masks.md` §2). -/
theorem down_injective_above_middle {s : ℕ} (hs : Fintype.card α < 2 * s)
    {f : Finset α → ℝ} (hsupp : SupportedOn s f) (hD : downOp f = 0) :
    f = 0 := by
  have hE := normSq_up_sub_down f
  rw [hD] at hE
  have hD0 : normSq (0 : Finset α → ℝ) = 0 := by simp [normSq, innerProd]
  rw [hD0, sub_zero] at hE
  have hRHS :
      ∑ S : Finset α, ((Fintype.card α : ℝ) - 2 * (S.card : ℝ)) * (f S * f S) =
      ((Fintype.card α : ℝ) - 2 * (s : ℝ)) * normSq f := by
    unfold normSq innerProd
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hcard : S.card = s
    · rw [hcard]
    · simp [hsupp S hcard]
  rw [hRHS] at hE
  have hneg : (Fintype.card α : ℝ) - 2 * (s : ℝ) < 0 := by
    have : (Fintype.card α : ℝ) < (2 * s : ℝ) := by exact_mod_cast hs
    linarith
  have hUnn : (0 : ℝ) ≤ normSq (upOp f) :=
    Finset.sum_nonneg fun S _ => mul_self_nonneg _
  have hfnn : (0 : ℝ) ≤ normSq f :=
    Finset.sum_nonneg fun S _ => mul_self_nonneg _
  have hfn0 : normSq f = 0 := by nlinarith
  exact (normSq_eq_zero_iff f).mp hfn0

/-- On the middle slice (`|α| = 2r`), `D` and `U` commute: `D (U f) = U (D f)`. -/
theorem comm_down_up_middle {r : ℕ} (hcard : Fintype.card α = 2 * r)
    {f : Finset α → ℝ} (hsupp : SupportedOn r f) :
    downOp (upOp f) = upOp (downOp f) := by
  funext S
  have h := comm_down_up f S
  by_cases hS : S.card = r
  · rw [hS, hcard] at h
    push_cast at h
    linarith
  · rw [hsupp S hS, mul_zero] at h
    linarith

/-- On the middle slice (`|α| = 2r`), `‖U f‖² = ‖D f‖²`. -/
theorem normSq_up_eq_down_middle {r : ℕ} (hcard : Fintype.card α = 2 * r)
    {f : Finset α → ℝ} (hsupp : SupportedOn r f) :
    normSq (upOp f) = normSq (downOp f) := by
  have h := normSq_up_sub_down f
  have h0 : ∑ S : Finset α, ((Fintype.card α : ℝ) - 2 * (S.card : ℝ)) * (f S * f S) = 0 := by
    refine Finset.sum_eq_zero fun S _ => ?_
    by_cases hS : S.card = r
    · rw [hS, hcard]; push_cast; ring
    · rw [hsupp S hS]; ring
  linarith

/-- On the middle slice (`|α| = 2r`), `ker D = ker U`. -/
theorem ker_down_eq_ker_up_middle {r : ℕ} (hcard : Fintype.card α = 2 * r)
    {f : Finset α → ℝ} (hsupp : SupportedOn r f) :
    downOp f = 0 ↔ upOp f = 0 := by
  rw [← normSq_eq_zero_iff (downOp f), ← normSq_eq_zero_iff (upOp f),
    normSq_up_eq_down_middle hcard hsupp]

end GradedOperators

section ExactMaskGain

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Linearity of `D` on additive masks: for `h ∈ ker D`, `D(g h) = 2 ∑_i λ_i D_i h`. -/
theorem down_maskOp_of_ker {h : Finset α → ℝ} (hD : downOp h = 0)
    (lam : α → ℝ) (S : Finset α) :
    downOp (maskOp lam h) S = 2 * ∑ i : α, lam i * delCoord i h S := by
  have hlin : downOp (maskOp lam h) S = ∑ i : α, lam i * downOp (signOp i h) S := by
    unfold downOp maskOp signOp
    simp_rw [Finset.sum_mul, mul_assoc]
    have hswap : ∀ j : α,
        (if j ∉ S then ∑ i : α, lam i * (signVal i (insert j S) * h (insert j S)) else 0) =
        ∑ i : α, lam i * (if j ∉ S then signVal i (insert j S) * h (insert j S) else 0) := by
      intro j
      by_cases hj : j ∉ S
      · simp [hj]
      · simp [hj]
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]
  rw [hlin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcomm := comm_down_sign i h S
  have hzero : signOp i (downOp h) S = 0 := by simp [signOp, hD]
  rw [hzero, sub_zero] at hcomm
  rw [hcomm]
  ring

/-- Exact Mask Gain Operator Identity (`Masks.md` §2):
    For `h ∈ ker D` on the middle slice and any additive mask `g = ∑_i λ_i Z_i`,
    `U (D (g h)) = 2 (g h)`. -/
theorem mask_gain_operator {r : ℕ} (hcard : Fintype.card α = 2 * r)
    {h : Finset α → ℝ} (hsupp : SupportedOn r h) (hD : downOp h = 0)
    (lam : α → ℝ) :
    upOp (downOp (maskOp lam h)) = fun S => 2 * maskOp lam h S := by
  have hU : upOp h = 0 := (ker_down_eq_ker_up_middle hcard hsupp).mp hD
  funext S
  have hstep : upOp (downOp (maskOp lam h)) S =
      2 * ∑ i : α, lam i * upOp (delCoord i h) S := by
    unfold upOp
    simp_rw [down_maskOp_of_ker hD lam]
    have hpull : ∀ j : α,
        (if j ∈ S then 2 * ∑ i : α, lam i * delCoord i h (S.erase j) else 0) =
        2 * ∑ i : α, lam i * (if j ∈ S then delCoord i h (S.erase j) else 0) := by
      intro j
      by_cases hj : j ∈ S
      · simp [hj]
      · simp [hj]
    simp_rw [hpull]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]
  rw [hstep, maskOp_eq_sum_signOp, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcomm := comm_up_del i h S
  have hzero : delCoord i (upOp h) S = 0 := by simp [delCoord, hU]
  rw [hzero, sub_zero] at hcomm
  rw [hcomm]

/-- Polarized Exact Mask Gain (`Masks.md` §2 + wreath cross-channel identity):
    `⟨D(g₀ h), D(g₁ h)⟩ = 2 ⟨g₀ h, g₁ h⟩`. -/
theorem mask_gain_inner {r : ℕ} (hcard : Fintype.card α = 2 * r)
    {h : Finset α → ℝ} (hsupp : SupportedOn r h) (hD : downOp h = 0)
    (lam₀ lam₁ : α → ℝ) :
    innerProd (downOp (maskOp lam₀ h)) (downOp (maskOp lam₁ h)) =
      2 * innerProd (maskOp lam₀ h) (maskOp lam₁ h) := by
  rw [upOp_adjoint]
  have hop := mask_gain_operator hcard hsupp hD lam₁
  have hcomm : innerProd (maskOp lam₀ h) (upOp (downOp (maskOp lam₁ h))) =
      innerProd (maskOp lam₀ h) (fun S => 2 * maskOp lam₁ h S) := by rw [hop]
  rw [hcomm]
  unfold innerProd
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => by ring

/-- **Exact Mask Gain Theorem** (`Masks.md` §2):
    `‖D(g h)‖² = 2 ‖g h‖²` for every middle-slice trade `h ∈ ker D` and every additive sign mask `g`. -/
theorem mask_gain_normSq {r : ℕ} (hcard : Fintype.card α = 2 * r)
    {h : Finset α → ℝ} (hsupp : SupportedOn r h) (hD : downOp h = 0)
    (lam : α → ℝ) :
    normSq (downOp (maskOp lam h)) = 2 * normSq (maskOp lam h) :=
  mask_gain_inner hcard hsupp hD lam lam

/-- Single-coordinate sign gain (`Masks.md` §2): `‖D(Z_i h)‖² = 2 ‖h‖²`. -/
theorem single_sign_gain {r : ℕ} (hcard : Fintype.card α = 2 * r)
    {h : Finset α → ℝ} (hsupp : SupportedOn r h) (hD : downOp h = 0) (i : α) :
    normSq (downOp (signOp i h)) = 2 * normSq h := by
  have heq : signOp i h = maskOp (fun j => if j = i then 1 else 0) h := by
    funext S
    simp [maskOp, signOp]
  rw [heq, mask_gain_normSq hcard hsupp hD, ← heq, normSq_signOp]

/-- Binary occupancy mask gain (`Masks.md` §2): `‖D(B_i h)‖² = (1/2) ‖h‖²`. -/
theorem binary_occupancy_gain {r : ℕ} (hcard : Fintype.card α = 2 * r)
    {h : Finset α → ℝ} (hsupp : SupportedOn r h) (hD : downOp h = 0) (i : α) :
    normSq (downOp (occOp i h)) = (1 / 2 : ℝ) * normSq h := by
  have hdecomp : ∀ S, occOp i h S = (1 / 2 : ℝ) * (h S + signOp i h S) := by
    intro S
    unfold occOp signOp signVal
    split_ifs <;> ring
  have hdown : downOp (occOp i h) = fun S => (1 / 2 : ℝ) * downOp (signOp i h) S := by
    funext S
    unfold downOp
    simp_rw [hdecomp]
    have hsplit :
        ∑ j : α, (if j ∉ S then (1 / 2 : ℝ) * (h (insert j S) + signOp i h (insert j S)) else 0) =
        (1 / 2 : ℝ) * (∑ j : α, if j ∉ S then h (insert j S) else 0) +
        (1 / 2 : ℝ) * (∑ j : α, if j ∉ S then signOp i h (insert j S) else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [hsplit]
    have hD0 : (∑ j : α, if j ∉ S then h (insert j S) else 0) = 0 := congrFun hD S
    rw [hD0]
    ring
  rw [hdown]
  have hnorm : normSq (fun S => (1 / 2 : ℝ) * downOp (signOp i h) S) =
      (1 / 4 : ℝ) * normSq (downOp (signOp i h)) := by
    unfold normSq innerProd
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => by ring
  rw [hnorm, single_sign_gain hcard hsupp hD i]
  ring

/-- Block sign mask evaluation: `(Z_B h) S = (2|S ∩ B| - |B|) h(S)`. -/
lemma blockMaskOp_apply (B : Finset α) (h : Finset α → ℝ) (S : Finset α) :
    blockMaskOp B h S = (2 * ((S ∩ B).card : ℝ) - (B.card : ℝ)) * h S := by
  unfold blockMaskOp maskOp signVal
  congr 1
  have h1 : ∀ i : α,
      (if i ∈ B then (1 : ℝ) else 0) * (if i ∈ S then 1 else -1) =
      (if i ∈ S ∩ B then (2 : ℝ) else 0) - (if i ∈ B then 1 else 0) := by
    intro i
    by_cases hB : i ∈ B <;> by_cases hS : i ∈ S
    · simp [hB, hS]; norm_num
    · simp [hB, hS]
    · simp [hB, hS]
    · simp [hB, hS]
  simp_rw [h1]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

/-- Block-variance deletion gain (used in Sprint 2 Part B): `‖D(Z_B h)‖² = 2 ‖Z_B h‖²`. -/
theorem block_mask_gain {r : ℕ} (hcard : Fintype.card α = 2 * r)
    {h : Finset α → ℝ} (hsupp : SupportedOn r h) (hD : downOp h = 0) (B : Finset α) :
    normSq (downOp (blockMaskOp B h)) = 2 * normSq (blockMaskOp B h) :=
  mask_gain_normSq hcard hsupp hD (fun i => if i ∈ B then 1 else 0)

/-- Joint residual odd-class vanishing (`Masks.md` §2):
    if a block `B` has odd cardinality and is killed by `Z_B`, then `h = 0`. -/
theorem odd_block_kills_mask_kernel {B : Finset α} (hodd : Odd B.card)
    {h : Finset α → ℝ} (hker : blockMaskOp B h = 0) :
    h = 0 := by
  funext S
  have hS : (2 * ((S ∩ B).card : ℝ) - (B.card : ℝ)) * h S = 0 := by
    rw [← blockMaskOp_apply, hker]; rfl
  rcases mul_eq_zero.mp hS with hcoeff | hh
  · exfalso
    have heqR : (2 * (S ∩ B).card : ℝ) = (B.card : ℝ) := by linarith
    have heqN : 2 * (S ∩ B).card = B.card := by exact_mod_cast heqR
    rcases hodd with ⟨k, hk⟩
    omega
  · exact hh

end ExactMaskGain

section OddOrbitAndMiddleTrade

/-- Anti-invariant iteration along a permutation `σ`: `f (σ^n x) = (-1)^n f x`. -/
lemma antiInvariant_iterate {X : Type*} {σ : Equiv.Perm X} {f : X → ℝ}
    (hanti : ∀ y, f (σ y) = -f y) (n : ℕ) (x : X) :
    f ((σ ^ n) x) = (-1 : ℝ) ^ n * f x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, hanti, ih, pow_succ']
    ring

/-- **Odd-Orbit / Anti-Invariant Collapse Lemma**:
    If `σ` has an odd period `k` at `x` (e.g. an odd-length orbit) and `f (σ y) = -f y`,
    then `f x = 0`. -/
theorem antiInvariant_vanishes_of_odd_period {X : Type*} {σ : Equiv.Perm X}
    {f : X → ℝ} (hanti : ∀ y, f (σ y) = -f y)
    {x : X} {k : ℕ} (hodd : Odd k) (hper : (σ ^ k) x = x) :
    f x = 0 := by
  have h := antiInvariant_iterate hanti k x
  rw [hper, hodd.neg_one_pow] at h
  linarith

/-- Odd-cardinality set cannot carry a balanced `±1` integer function. -/
theorem odd_card_no_balanced_pm1_int {X : Type*} (O : Finset X) (hodd : Odd O.card)
    {f : X → ℤ} (hpm : ∀ x ∈ O, f x = 1 ∨ f x = -1) :
    ∑ x ∈ O, f x ≠ 0 := by
  intro hsum
  have hmod : (∑ x ∈ O, f x) % 2 = (O.card : ℤ) % 2 := by
    have hdiff : 2 ∣ ((∑ x ∈ O, f x) - (O.card : ℤ)) := by
      have hcard : (O.card : ℤ) = ∑ _x ∈ O, (1 : ℤ) := by simp
      rw [hcard, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun x hx => ?_
      rcases hpm x hx with h1 | hm1
      · rw [h1]; norm_num
      · rw [hm1]; norm_num
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdiff)
  rw [hsum] at hmod
  rcases hodd with ⟨k, hk⟩
  omega

/-- Real corollary: an odd-cardinality class cannot carry a balanced `±1` real function. -/
theorem odd_card_no_balanced_pm1_real {X : Type*} (O : Finset X) (hodd : Odd O.card)
    {f : X → ℝ} (hpm : ∀ x ∈ O, f x = 1 ∨ f x = -1) :
    ∑ x ∈ O, f x ≠ 0 := by
  classical
  let g : X → ℤ := fun x => if f x = 1 then 1 else -1
  have hgpm : ∀ x ∈ O, g x = 1 ∨ g x = -1 := by
    intro x _
    dsimp [g]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hfg : ∀ x ∈ O, (g x : ℝ) = f x := by
    intro x hx
    dsimp [g]
    rcases hpm x hx with h1 | hm1
    · rw [if_pos h1, h1]; norm_num
    · have hne : f x ≠ 1 := by linarith
      rw [if_neg hne, hm1]; norm_num
  intro hsum
  have hcast : ((∑ x ∈ O, g x : ℤ) : ℝ) = 0 := by
    rw [Int.cast_sum]
    rw [Finset.sum_congr rfl hfg]
    exact hsum
  have hz : ∑ x ∈ O, g x = 0 := by exact_mod_cast hcast
  exact odd_card_no_balanced_pm1_int O hodd hgpm hz

section MiddleTradeComplementation

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Every lower containment sum (`|T| < r`) of a middle trade `f ∈ ker D` vanishes (`Masks.md` §3). -/
theorem lower_containment_sum_eq_zero {r : ℕ} {f : Finset α → ℝ}
    (hsupp : SupportedOn r f) (hD : downOp f = 0) :
    ∀ d : ℕ, ∀ T : Finset α, T.card + (d + 1) = r →
      (∑ S ∈ Finset.univ.filter (fun S => T ⊆ S), f S) = 0 := by
  intro d
  induction d with
  | zero =>
    intro T hT
    have hDT : (∑ i : α, if i ∉ T then f (insert i T) else 0) = 0 := congrFun hD T
    have hsum :
        (∑ S ∈ Finset.univ.filter (fun S => T ⊆ S), f S) =
        ∑ i : α, if i ∉ T then f (insert i T) else 0 := by
      have hfilt :
          (∑ S ∈ Finset.univ.filter (fun S => T ⊆ S), f S) =
          ∑ S ∈ Finset.univ.filter (fun S => T ⊆ S ∧ S.card = r), f S := by
        symm
        refine Finset.sum_subset ?_ ?_
        · intro S hS
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
          exact hS.1
        · intro S hS hnot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hS hnot
          exact hsupp S (hnot hS)
      rw [hfilt]
      have hR : (∑ i : α, if i ∉ T then f (insert i T) else 0) =
          ∑ i ∈ Finset.univ.filter (fun i => i ∉ T), f (insert i T) := by
        rw [Finset.sum_filter]
      rw [hR]
      symm
      refine Finset.sum_bij (fun i _ => insert i T) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        refine ⟨Finset.subset_insert i T, ?_⟩
        rw [Finset.card_insert_of_notMem hi]
        omega
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        have hm : i₁ ∈ insert i₂ T := by rw [← heq]; exact Finset.mem_insert_self i₁ T
        rcases Finset.mem_insert.mp hm with rfl | hmem
        · rfl
        · exact False.elim (hi₁ hmem)
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        have hpos : 0 < (S \ T).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS.1]
          omega
        rcases Finset.card_pos.mp hpos with ⟨i, hi⟩
        rw [Finset.mem_sdiff] at hi
        refine ⟨i, by simp [hi.2], ?_⟩
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · exact Finset.insert_subset hi.1 hS.1
        · rw [Finset.card_insert_of_notMem hi.2]
          omega
      · intro _ _; rfl
    rw [hsum, hDT]
  | succ k ih =>
    intro T hT
    have hdouble :
        (∑ i ∈ Finset.univ.filter (fun i => i ∉ T),
          ∑ S ∈ Finset.univ.filter (fun S => insert i T ⊆ S), f S) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      apply ih (insert i T)
      rw [Finset.card_insert_of_notMem hi]
      omega
    have hswap :
        (∑ i ∈ Finset.univ.filter (fun i => i ∉ T),
          ∑ S ∈ Finset.univ.filter (fun S => insert i T ⊆ S), f S) =
        ((k + 2 : ℕ) : ℝ) * ∑ S ∈ Finset.univ.filter (fun S => T ⊆ S), f S := by
      simp_rw [Finset.sum_filter]
      have hpull : ∀ a : α,
          (if a ∉ T then ∑ S : Finset α, if insert a T ⊆ S then f S else 0 else 0) =
          ∑ S : Finset α, if a ∉ T then if insert a T ⊆ S then f S else 0 else 0 := by
        intro a; by_cases ha : a ∉ T <;> simp [ha]
      simp_rw [hpull]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hTS : T ⊆ S
      · by_cases hcardS : S.card = r
        · have hterm : ∀ i : α,
              (if i ∉ T then if insert i T ⊆ S then f S else 0 else 0) =
              if i ∈ S \ T then f S else 0 := by
            intro i
            by_cases hiT : i ∉ T
            · by_cases hiS : i ∈ S
              · have hins : insert i T ⊆ S := Finset.insert_subset hiS hTS
                simp [hiT, hiS, hins]
              · have hnins : ¬ insert i T ⊆ S := fun h => hiS (h (Finset.mem_insert_self i T))
                simp [hiT, hiS, hnins]
            · simp [hiT]
          simp_rw [hterm]
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
          simp only [hTS, ↓reduceIte]
          congr 1
          have hdiff : (S \ T).card = k + 2 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTS, hcardS]
            omega
          exact_mod_cast hdiff
        · have hfS : f S = 0 := hsupp S hcardS
          simp [hfS, hTS]
      · have hzero : ∀ i : α,
            (if i ∉ T then if insert i T ⊆ S then f S else 0 else 0) = 0 := by
          intro i
          by_cases hiT : i ∉ T
          · have hnins : ¬ insert i T ⊆ S := fun h =>
              hTS (Finset.Subset.trans (Finset.subset_insert i T) h)
            simp [hiT, hnins]
          · simp [hiT]
        simp [hzero, hTS]
    rw [hswap] at hdouble
    have hpos : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hdouble).resolve_left hpos

omit [Fintype α] in
/-- Alternating sum over subsets of a finite set `U` equals `1` if `U = ∅`, else `0`. -/
lemma sum_neg_one_pow_card_powerset (U : Finset α) :
    (∑ V ∈ U.powerset, (-1 : ℝ) ^ V.card) = if U = ∅ then 1 else 0 := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hne : insert a s ≠ ∅ := Finset.insert_ne_empty a s
    simp only [hne, ↓reduceIte]
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have hcard : ∀ V ∈ s.powerset, (-1 : ℝ) ^ (insert a V).card = -((-1 : ℝ) ^ V.card) := by
          intro V hV
          have haV : a ∉ V := fun h => ha (Finset.mem_powerset.mp hV h)
          rw [Finset.card_insert_of_notMem haV, pow_succ]
          ring
        rw [Finset.sum_congr rfl hcard, Finset.sum_neg_distrib]
        ring
      · intro V₁ hV₁ V₂ hV₂ heq
        have ha₁ : a ∉ V₁ := fun h => ha (Finset.mem_powerset.mp hV₁ h)
        have ha₂ : a ∉ V₂ := fun h => ha (Finset.mem_powerset.mp hV₂ h)
        have e1 := Finset.erase_insert ha₁
        have e2 := Finset.erase_insert ha₂
        rw [← e1, ← e2, heq]
    · rw [Finset.disjoint_left]
      intro V hV hImg
      rcases Finset.mem_image.mp hImg with ⟨W, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hV (Finset.mem_insert_self a W))

/-- **Exact Intersection-Fiber Sum (`Masks.md` §3)**:
    For any middle trade `f ∈ ker D` supported on `r`-sets, any `r`-set `A`, and any `I ⊆ A`:
    `∑_{S : S ∩ A = I} f S = (-1)^(r - |I|) f A`. -/
theorem intersection_fiber_sum {r : ℕ} {f : Finset α → ℝ}
    (hsupp : SupportedOn r f) (hD : downOp f = 0)
    {A I : Finset α} (hA : A.card = r) (hIA : I ⊆ A) :
    (∑ S ∈ Finset.univ.filter (fun S => S ∩ A = I), f S) =
      (-1 : ℝ) ^ (r - I.card) * f A := by
  have hLHS :
      (∑ V ∈ (A \ I).powerset, (-1 : ℝ) ^ V.card *
        ∑ S ∈ Finset.univ.filter (fun S => I ∪ V ⊆ S), f S) =
      (-1 : ℝ) ^ (r - I.card) * f A := by
    rw [Finset.sum_eq_single (A \ I)]
    · have hU : I ∪ (A \ I) = A := Finset.union_sdiff_of_subset hIA
      rw [hU, Finset.card_sdiff, Finset.inter_eq_left.mpr hIA, hA]
      congr 1
      rw [Finset.sum_eq_single A]
      · intro S hS hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        by_cases hcardS : S.card = r
        · exfalso
          exact hne (Finset.eq_of_subset_of_card_le hS (by omega)).symm
        · exact hsupp S hcardS
      · intro hnot
        exfalso
        exact hnot (by simp)
    · intro V hV hne
      have hVsub : V ⊆ A \ I := Finset.mem_powerset.mp hV
      have hssub : V ⊂ A \ I := Finset.ssubset_iff_subset_ne.mpr ⟨hVsub, hne⟩
      have hdisj : Disjoint I V :=
        Finset.disjoint_sdiff.mono_right hVsub
      have hcardUV : (I ∪ V).card < r := by
        rw [Finset.card_union_of_disjoint hdisj]
        have hlt : V.card < (A \ I).card := Finset.card_lt_card hssub
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hIA, hA] at hlt
        have hle : I.card ≤ r := by
          rw [← hA]; exact Finset.card_le_card hIA
        omega
      have hzero : (∑ S ∈ Finset.univ.filter (fun S => I ∪ V ⊆ S), f S) = 0 := by
        refine lower_containment_sum_eq_zero hsupp hD (r - (I ∪ V).card - 1) (I ∪ V) ?_
        omega
      rw [hzero, mul_zero]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_powerset.mpr (Finset.Subset.refl _))
  have hRHS :
      (∑ V ∈ (A \ I).powerset, (-1 : ℝ) ^ V.card *
        ∑ S ∈ Finset.univ.filter (fun S => I ∪ V ⊆ S), f S) =
      ∑ S ∈ Finset.univ.filter (fun S => S ∩ A = I), f S := by
    simp_rw [Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hIS : I ⊆ S
    · have hinner :
          (∑ V ∈ (A \ I).powerset, if I ∪ V ⊆ S then (-1 : ℝ) ^ V.card * f S else 0) =
          (∑ V ∈ ((S ∩ A) \ I).powerset, (-1 : ℝ) ^ V.card) * f S := by
        rw [Finset.sum_mul, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext V
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.union_subset_iff]
        constructor
        · rintro ⟨hVAI, _, hVS⟩ x hx
          have hxAI := hVAI hx
          rw [Finset.mem_sdiff] at hxAI ⊢
          exact ⟨Finset.mem_inter.mpr ⟨hVS hx, hxAI.1⟩, hxAI.2⟩
        · intro hV
          refine ⟨?_, hIS, ?_⟩
          · intro x hx
            have hx' := hV hx
            rw [Finset.mem_sdiff, Finset.mem_inter] at hx'
            exact Finset.mem_sdiff.mpr ⟨hx'.1.2, hx'.2⟩
          · intro x hx
            have hx' := hV hx
            rw [Finset.mem_sdiff, Finset.mem_inter] at hx'
            exact hx'.1.1
      rw [hinner, sum_neg_one_pow_card_powerset]
      have hiff : (S ∩ A) \ I = ∅ ↔ S ∩ A = I := by
        rw [Finset.sdiff_eq_empty_iff_subset]
        constructor
        · intro hsub
          exact Finset.Subset.antisymm hsub (Finset.subset_inter hIS hIA)
        · intro heq; rw [heq]
      by_cases heq : S ∩ A = I
      · simp [heq]
      · have h0 : (S ∩ A) \ I ≠ ∅ := fun h => heq (hiff.mp h)
        simp [heq, h0]
    · have hneq : S ∩ A ≠ I := fun heq => hIS (by rw [← heq]; exact Finset.inter_subset_left)
      simp only [hneq, ↓reduceIte]
      refine Finset.sum_eq_zero fun V _ => ?_
      have hnot : ¬ I ∪ V ⊆ S := fun h => hIS (Finset.Subset.trans Finset.subset_union_left h)
      simp [hnot]
  rw [← hRHS, hLHS]

/-- **Complementation Sign on Middle Trades (`Masks.md` §3)**:
    On a universe of size `2r`, every middle trade `f ∈ ker D` satisfies `f (Aᶜ) = (-1)^r f A`. -/
theorem complementation_sign_middle {r : ℕ} (hcard : Fintype.card α = 2 * r)
    {f : Finset α → ℝ} (hsupp : SupportedOn r f) (hD : downOp f = 0)
    {A : Finset α} (hA : A.card = r) :
    f Aᶜ = (-1 : ℝ) ^ r * f A := by
  have h := intersection_fiber_sum hsupp hD hA (Finset.empty_subset A)
  simp only [Finset.card_empty, Nat.sub_zero] at h
  rw [← h]
  symm
  rw [Finset.sum_eq_single Aᶜ]
  · intro S hS hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    by_cases hcardS : S.card = r
    · exfalso
      have hsub : S ⊆ Aᶜ := by
        intro x hx
        rw [Finset.mem_compl]
        intro hxA
        have : x ∈ S ∩ A := Finset.mem_inter.mpr ⟨hx, hxA⟩
        rw [hS] at this
        exact Finset.notMem_empty x this
      have hcardC : Aᶜ.card = r := by
        rw [Finset.card_compl, hcard, hA]
        omega
      exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
    · exact hsupp S hcardS
  · intro hnot
    exfalso
    apply hnot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    ext x
    simp

/-- **Parity of `r` in a Switching Collision (`Masks.md` §3)**:
    If a middle trade satisfies `f A ≠ 0` and `f (Aᶜ) = -f A`, then `r` must be odd. -/
theorem collision_forces_odd_r {r : ℕ} (hcard : Fintype.card α = 2 * r)
    {f : Finset α → ℝ} (hsupp : SupportedOn r f) (hD : downOp f = 0)
    {A : Finset α} (hA : A.card = r) (hne : f A ≠ 0) (hanti : f Aᶜ = -f A) :
    Odd r := by
  have hcomp := complementation_sign_middle hcard hsupp hD hA
  rw [hanti] at hcomp
  rcases Nat.even_or_odd r with heven | hodd
  · exfalso
    rw [heven.neg_one_pow] at hcomp
    have hzero : f A = 0 := by linarith
    exact hne hzero
  · exact hodd

/-- **Support Lower Bound `2^r` (`Masks.md` §3)**:
    Every nonzero middle trade on `r`-sets has support cardinality at least `2^r`. -/
theorem support_card_ge_two_pow {r : ℕ} {f : Finset α → ℝ}
    (hsupp : SupportedOn r f) (hD : downOp f = 0)
    {A : Finset α} (hA : A.card = r) (hne : f A ≠ 0) :
    2 ^ r ≤ (Finset.univ.filter (fun S : Finset α => f S ≠ 0)).card := by
  have hsurj : A.powerset ⊆
      (Finset.univ.filter (fun S : Finset α => f S ≠ 0)).image (fun S => S ∩ A) := by
    intro I hI
    have hIA : I ⊆ A := Finset.mem_powerset.mp hI
    have hsum := intersection_fiber_sum hsupp hD hA hIA
    have hsum_ne : (∑ S ∈ Finset.univ.filter (fun S => S ∩ A = I), f S) ≠ 0 := by
      rw [hsum]
      refine mul_ne_zero (pow_ne_zero _ (by norm_num)) hne
    rcases Finset.exists_ne_zero_of_sum_ne_zero hsum_ne with ⟨S, hS, hfS⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact Finset.mem_image.mpr ⟨S, by simp [hfS], hS⟩
  calc
    2 ^ r = A.powerset.card := by rw [Finset.card_powerset, hA]
    _ ≤ ((Finset.univ.filter (fun S : Finset α => f S ≠ 0)).image (fun S => S ∩ A)).card :=
        Finset.card_le_card hsurj
    _ ≤ (Finset.univ.filter (fun S : Finset α => f S ≠ 0)).card := Finset.card_image_le

end MiddleTradeComplementation

section ImprimitiveBlockContiguity

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Lift a subset of subtype `B` back to `Finset α`. -/
private def liftBlock (B : Finset α) (A : Finset {x : α // x ∈ B}) : Finset α :=
  A.image Subtype.val

omit [Fintype α] in
private lemma liftBlock_subset (B : Finset α) (A : Finset {x : α // x ∈ B}) :
    liftBlock B A ⊆ B := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨⟨y, hy⟩, _, rfl⟩
  exact hy

omit [Fintype α] in
private lemma liftBlock_card (B : Finset α) (A : Finset {x : α // x ∈ B}) :
    (liftBlock B A).card = A.card := by
  unfold liftBlock
  exact Finset.card_image_of_injective A Subtype.val_injective

omit [Fintype α] in
private lemma liftBlock_inter_self (B : Finset α) (A : Finset {x : α // x ∈ B})
    (E : Finset α) (hdisj : Disjoint B E) :
    (liftBlock B A ∪ E) ∩ B = liftBlock B A := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨hxL | hxE, hxB⟩
    · exact hxL
    · exact False.elim ((Finset.disjoint_left.mp hdisj) hxB hxE)
  · intro hxL
    exact ⟨Or.inl hxL, liftBlock_subset B A hxL⟩

omit [Fintype α] in
private lemma liftBlock_insert (B : Finset α) (A : Finset {x : α // x ∈ B})
    (u : {x : α // x ∈ B}) :
    liftBlock B (insert u A) = insert u.val (liftBlock B A) := by
  unfold liftBlock
  exact Finset.image_insert Subtype.val u A

omit [Fintype α] in
private lemma liftBlock_erase (B : Finset α) (A : Finset {x : α // x ∈ B})
    (u : {x : α // x ∈ B}) :
    liftBlock B (A.erase u) = (liftBlock B A).erase u.val := by
  ext x
  simp only [liftBlock, Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨w, ⟨hne, hwA⟩, rfl⟩
    exact ⟨fun heq => hne (Subtype.ext heq), ⟨w, hwA, rfl⟩⟩
  · rintro ⟨hne, ⟨w, hwA, rfl⟩⟩
    exact ⟨w, ⟨fun heq => hne (congrArg Subtype.val heq), hwA⟩, rfl⟩

omit [Fintype α] in
private lemma inter_union_sdiff_eq (T B : Finset α) : (T ∩ B) ∪ (T \ B) = T := by
  ext x
  by_cases hx : x ∈ B <;> simp [hx]

/-- **Imprimitive Block-Occupancy Step-Down Theorem (Sprint 2 Part B)**:
    If `f ∈ ker D` is a middle trade on `r`-sets and `f T ≠ 0` with `|T ∩ B| > |B| / 2`,
    then `supp(f)` MUST contain a set `S` with `|S ∩ B| = |T ∩ B| - 1`.
    In particular, no single-multiset imprimitive middle trade can have an above-half block
    occupancy `v > b / 2` without `v - 1` also occurring in the multiset. -/
theorem block_occupancy_step_down {r : ℕ} {f : Finset α → ℝ}
    (hsupp : SupportedOn r f) (hD : downOp f = 0)
    (B T : Finset α) (hfT : f T ≠ 0) (hgt : B.card < 2 * (T ∩ B).card) :
    ∃ S : Finset α, f S ≠ 0 ∧ (S ∩ B).card = (T ∩ B).card - 1 := by
  by_contra hno
  push Not at hno
  let E : Finset α := T \ B
  let v : ℕ := (T ∩ B).card
  have hdisj : Disjoint B E := Finset.disjoint_sdiff
  have hTcard : T.card = r := by
    by_contra hne
    exact hfT (hsupp T hne)
  have hvE : v + E.card = r := by
    have hpart : (T ∩ B).card + (T \ B).card = T.card := by
      have hu : (T ∩ B) ∪ (T \ B) = T := inter_union_sdiff_eq T B
      have hd : Disjoint (T ∩ B) (T \ B) :=
        Finset.disjoint_sdiff.mono_left Finset.inter_subset_right
      rw [← Finset.card_union_of_disjoint hd, hu]
    dsimp only [v, E]
    omega
  let g : Finset {x : α // x ∈ B} → ℝ := fun A => f (liftBlock B A ∪ E)
  have hgsupp : SupportedOn v g := by
    intro A hA
    dsimp only [g]
    apply hsupp
    have hd : Disjoint (liftBlock B A) E := hdisj.mono_left (liftBlock_subset B A)
    rw [Finset.card_union_of_disjoint hd, liftBlock_card]
    omega
  have hgD : downOp g = 0 := by
    funext R₁
    by_cases hR₁ : R₁.card + 1 = v
    · let R : Finset α := liftBlock B R₁ ∪ E
      have hDR : downOp f R = 0 := congrFun hD R
      unfold downOp at hDR ⊢
      have hR_inter : R ∩ B = liftBlock B R₁ := liftBlock_inter_self B R₁ E hdisj
      have hR_card : (R ∩ B).card = v - 1 := by
        rw [hR_inter, liftBlock_card]; omega
      have hsplit :
          (∑ i : α, if i ∉ R then f (insert i R) else 0) =
          ∑ i ∈ B, if i ∉ R then f (insert i R) else 0 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ B) fun i _ hiB => ?_
        by_cases hiR : i ∉ R
        · rw [if_pos hiR]
          have hcard_ins : ((insert i R) ∩ B).card = v - 1 := by
            have heq : (insert i R) ∩ B = R ∩ B := by
              ext x
              simp only [Finset.mem_inter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hxR, hxB⟩
                · exact False.elim (hiB hxB)
                · exact ⟨hxR, hxB⟩
              · rintro ⟨hxR, hxB⟩
                exact ⟨Or.inr hxR, hxB⟩
            rw [heq, hR_card]
          by_contra hne
          exact hno (insert i R) hne hcard_ins
        · simp [hiR]
      rw [hsplit] at hDR
      have hattach :
          (∑ u : {x : α // x ∈ B}, if u ∉ R₁ then g (insert u R₁) else 0) =
          ∑ i ∈ B, if i ∉ R then f (insert i R) else 0 := by
        rw [← Finset.sum_attach B (fun i => if i ∉ R then f (insert i R) else 0)]
        have huniv : (Finset.univ : Finset {x : α // x ∈ B}) = B.attach := rfl
        rw [huniv]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hmem_iff : u ∈ R₁ ↔ u.val ∈ R := by
          dsimp only [R]
          rw [Finset.mem_union]
          constructor
          · intro hu; exact Or.inl (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
          · rintro (huL | huE)
            · rcases Finset.mem_image.mp huL with ⟨w, hw, hweq⟩
              have : w = u := Subtype.ext hweq
              exact this ▸ hw
            · exact False.elim ((Finset.disjoint_left.mp hdisj) u.property huE)
        by_cases hu : u ∉ R₁
        · have huR : u.val ∉ R := fun h => hu (hmem_iff.mpr h)
          simp only [hu, huR, not_false_eq_true, ↓reduceIte, g, R, liftBlock_insert,
            Finset.insert_union]
        · have huR : ¬ u.val ∉ R := fun h => hu (fun hm => h (hmem_iff.mp hm))
          simp [hu, huR]
      rw [hattach, hDR]; rfl
    · unfold downOp
      refine Finset.sum_eq_zero fun u _ => ?_
      by_cases hu : u ∉ R₁
      · rw [if_pos hu]
        apply hgsupp
        rw [Finset.card_insert_of_notMem hu]
        exact hR₁
      · simp [hu]
  have hBcard : Fintype.card {x : α // x ∈ B} < 2 * v := by
    rw [Fintype.card_coe]; exact hgt
  have hg0 : g = 0 := down_injective_above_middle hBcard hgsupp hgD
  let A_T : Finset {x : α // x ∈ B} := B.attach.filter (fun u => u.val ∈ T)
  have hliftAT : liftBlock B A_T = T ∩ B := by
    ext x
    simp only [liftBlock, A_T, Finset.mem_image, Finset.mem_filter, Finset.mem_attach,
      true_and, Finset.mem_inter]
    constructor
    · rintro ⟨⟨y, hyB⟩, hyT, rfl⟩; exact ⟨hyT, hyB⟩
    · rintro ⟨hxT, hxB⟩; exact ⟨⟨x, hxB⟩, hxT, rfl⟩
  have hATunion : liftBlock B A_T ∪ E = T := by
    rw [hliftAT]; exact inter_union_sdiff_eq T B
  have hgAT : g A_T = 0 := congrFun hg0 A_T
  dsimp only [g] at hgAT
  rw [hATunion] at hgAT
  exact hfT hgAT

/-- **Imprimitive Block-Occupancy Step-Up Theorem (Sprint 2 Part B)**:
    If `f ∈ ker D` is a middle trade on `r`-sets of a `2r`-set and `f T ≠ 0` with `|T ∩ B| < |B| / 2`,
    then `supp(f)` MUST contain a set `S` with `|S ∩ B| = |T ∩ B| + 1`. -/
theorem block_occupancy_step_up {r : ℕ} (hcard : Fintype.card α = 2 * r)
    {f : Finset α → ℝ} (hsupp : SupportedOn r f) (hD : downOp f = 0)
    (B T : Finset α) (hfT : f T ≠ 0) (hlt : 2 * (T ∩ B).card < B.card) :
    ∃ S : Finset α, f S ≠ 0 ∧ (S ∩ B).card = (T ∩ B).card + 1 := by
  have hU : upOp f = 0 := (ker_down_eq_ker_up_middle hcard hsupp).mp hD
  by_contra hno
  push Not at hno
  let E : Finset α := T \ B
  let v : ℕ := (T ∩ B).card
  have hdisj : Disjoint B E := Finset.disjoint_sdiff
  have hTcard : T.card = r := by
    by_contra hne
    exact hfT (hsupp T hne)
  have hvE : v + E.card = r := by
    have hpart : (T ∩ B).card + (T \ B).card = T.card := by
      have hu : (T ∩ B) ∪ (T \ B) = T := inter_union_sdiff_eq T B
      have hd : Disjoint (T ∩ B) (T \ B) :=
        Finset.disjoint_sdiff.mono_left Finset.inter_subset_right
      rw [← Finset.card_union_of_disjoint hd, hu]
    dsimp only [v, E]
    omega
  let g : Finset {x : α // x ∈ B} → ℝ := fun A => f (liftBlock B A ∪ E)
  have hgsupp : SupportedOn v g := by
    intro A hA
    dsimp only [g]
    apply hsupp
    have hd : Disjoint (liftBlock B A) E := hdisj.mono_left (liftBlock_subset B A)
    rw [Finset.card_union_of_disjoint hd, liftBlock_card]
    omega
  have hgU : upOp g = 0 := by
    funext U₁
    by_cases hU₁ : U₁.card = v + 1
    · let U : Finset α := liftBlock B U₁ ∪ E
      have hUU : upOp f U = 0 := congrFun hU U
      unfold upOp at hUU ⊢
      have hU_inter : U ∩ B = liftBlock B U₁ := liftBlock_inter_self B U₁ E hdisj
      have hU_card : (U ∩ B).card = v + 1 := by
        rw [hU_inter, liftBlock_card]; exact hU₁
      have hsplit :
          (∑ i : α, if i ∈ U then f (U.erase i) else 0) =
          ∑ i ∈ B, if i ∈ U then f (U.erase i) else 0 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ B) fun i _ hiB => ?_
        by_cases hiU : i ∈ U
        · simp only [hiU, ↓reduceIte]
          have hcard_er : ((U.erase i) ∩ B).card = v + 1 := by
            have heq : (U.erase i) ∩ B = U ∩ B := by
              ext x
              simp only [Finset.mem_inter, Finset.mem_erase]
              constructor
              · rintro ⟨⟨_, hxU⟩, hxB⟩; exact ⟨hxU, hxB⟩
              · rintro ⟨hxU, hxB⟩
                have hne : x ≠ i := fun h => hiB (h ▸ hxB)
                exact ⟨⟨hne, hxU⟩, hxB⟩
            rw [heq, hU_card]
          by_contra hne
          exact hno (U.erase i) hne hcard_er
        · simp [hiU]
      rw [hsplit] at hUU
      have hattach :
          (∑ u : {x : α // x ∈ B}, if u ∈ U₁ then g (U₁.erase u) else 0) =
          ∑ i ∈ B, if i ∈ U then f (U.erase i) else 0 := by
        rw [← Finset.sum_attach B (fun i => if i ∈ U then f (U.erase i) else 0)]
        have huniv : (Finset.univ : Finset {x : α // x ∈ B}) = B.attach := rfl
        rw [huniv]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hmem_iff : u ∈ U₁ ↔ u.val ∈ U := by
          dsimp only [U]
          rw [Finset.mem_union]
          constructor
          · intro hu; exact Or.inl (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
          · rintro (huL | huE)
            · rcases Finset.mem_image.mp huL with ⟨w, hw, hweq⟩
              have : w = u := Subtype.ext hweq
              exact this ▸ hw
            · exact False.elim ((Finset.disjoint_left.mp hdisj) u.property huE)
        by_cases hu : u ∈ U₁
        · have huU : u.val ∈ U := hmem_iff.mp hu
          have huNotE : u.val ∉ E := Finset.disjoint_left.mp hdisj u.property
          have heraseU : U.erase u.val = liftBlock B (U₁.erase u) ∪ E := by
            dsimp only [U]
            rw [liftBlock_erase, Finset.erase_union_distrib, Finset.erase_eq_of_notMem huNotE]
          simp only [hu, huU, ↓reduceIte, g, heraseU]
        · have huU : u.val ∉ U := fun h => hu (hmem_iff.mpr h)
          simp [hu, huU]
      rw [hattach, hUU]; rfl
    · unfold upOp
      refine Finset.sum_eq_zero fun u _ => ?_
      by_cases hu : u ∈ U₁
      · rw [if_pos hu]
        apply hgsupp
        have hpos : 0 < U₁.card := Finset.card_pos.mpr ⟨u, hu⟩
        rw [Finset.card_erase_of_mem hu]
        omega
      · simp [hu]
  have hBcard : 2 * v < Fintype.card {x : α // x ∈ B} := by
    rw [Fintype.card_coe]; exact hlt
  have hg0 : g = 0 := up_injective_below_middle hBcard hgsupp hgU
  let A_T : Finset {x : α // x ∈ B} := B.attach.filter (fun u => u.val ∈ T)
  have hliftAT : liftBlock B A_T = T ∩ B := by
    ext x
    simp only [liftBlock, A_T, Finset.mem_image, Finset.mem_filter, Finset.mem_attach,
      true_and, Finset.mem_inter]
    constructor
    · rintro ⟨⟨y, hyB⟩, hyT, rfl⟩; exact ⟨hyT, hyB⟩
    · rintro ⟨hxT, hxB⟩; exact ⟨⟨x, hxB⟩, hxT, rfl⟩
  have hATunion : liftBlock B A_T ∪ E = T := by
    rw [hliftAT]; exact inter_union_sdiff_eq T B
  have hgAT : g A_T = 0 := congrFun hg0 A_T
  dsimp only [g] at hgAT
  rw [hATunion] at hgAT
  exact hfT hgAT

/-- **Two-Block Even-Size Balance Corollary (Sprint 2 Part B)**:
    For `q = 2` blocks (`B` and `Bᶜ`) of even size `b`, ANY nonzero middle trade on `2b` points
    supported on a single unordered block-count multiset `{v, b - v}` MUST be strictly
    block-balanced (`2 * v = b`). -/
theorem two_block_even_forces_balanced {b : ℕ} (hcard : Fintype.card α = 2 * b)
    (heven : Even b) {f : Finset α → ℝ} (hsupp : SupportedOn b f) (hD : downOp f = 0)
    (B T : Finset α) (hB : B.card = b) (hfT : f T ≠ 0)
    (hsingle : ∀ S : Finset α, f S ≠ 0 →
      (S ∩ B).card = (T ∩ B).card ∨ (S ∩ B).card + (T ∩ B).card = b) :
    2 * (T ∩ B).card = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rcases block_occupancy_step_up hcard hsupp hD B T hfT (by omega) with ⟨S, hfS, hS⟩
    rcases hsingle S hfS with h1 | h2
    · omega
    · rcases heven with ⟨k, hk⟩; omega
  · rcases block_occupancy_step_down hsupp hD B T hfT (by omega) with ⟨S, hfS, hS⟩
    rcases hsingle S hfS with h1 | h2
    · omega
    · rcases heven with ⟨k, hk⟩; omega

end ImprimitiveBlockContiguity

end OddOrbitAndMiddleTrade

end SwitchingMasks

#print axioms SwitchingMasks.upOp_adjoint
#print axioms SwitchingMasks.comm_down_sign
#print axioms SwitchingMasks.comm_up_del
#print axioms SwitchingMasks.comm_down_up
#print axioms SwitchingMasks.normSq_up_sub_down
#print axioms SwitchingMasks.up_injective_below_middle
#print axioms SwitchingMasks.down_injective_above_middle
#print axioms SwitchingMasks.comm_down_up_middle
#print axioms SwitchingMasks.ker_down_eq_ker_up_middle
#print axioms SwitchingMasks.down_maskOp_of_ker
#print axioms SwitchingMasks.mask_gain_operator
#print axioms SwitchingMasks.mask_gain_inner
#print axioms SwitchingMasks.mask_gain_normSq
#print axioms SwitchingMasks.single_sign_gain
#print axioms SwitchingMasks.binary_occupancy_gain
#print axioms SwitchingMasks.block_mask_gain
#print axioms SwitchingMasks.odd_block_kills_mask_kernel
#print axioms SwitchingMasks.antiInvariant_vanishes_of_odd_period
#print axioms SwitchingMasks.odd_card_no_balanced_pm1_int
#print axioms SwitchingMasks.odd_card_no_balanced_pm1_real
#print axioms SwitchingMasks.lower_containment_sum_eq_zero
#print axioms SwitchingMasks.intersection_fiber_sum
#print axioms SwitchingMasks.complementation_sign_middle
#print axioms SwitchingMasks.collision_forces_odd_r
#print axioms SwitchingMasks.support_card_ge_two_pow
#print axioms SwitchingMasks.block_occupancy_step_down
#print axioms SwitchingMasks.block_occupancy_step_up
#print axioms SwitchingMasks.two_block_even_forces_balanced
