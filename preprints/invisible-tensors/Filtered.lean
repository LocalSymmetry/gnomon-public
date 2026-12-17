import Mathlib.Data.ENat.Lattice
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Find

/-!
# Invisible tensors, elimination and the exact support distance

Take arbitrary test families over a field and use all product tests of total
grade strictly less than t. No nesting assumption is required. Negatively
indexed tests are absent. In an increasing filtration the one-sided kernel
at i is the perpendicular of the tests at i-1. Empty nonzero spectra have
distance infinity, including matrices on empty rectangles.
-/

namespace Gnomon

open scoped ENat

variable {K X Y : Type*} [Field K] [Fintype X] [Fintype Y]

/-- Tests indexed by grade. We only need the test vectors, not their spans. -/
abbrev Tests (K X : Type*) := ℕ → (X → K) → Prop

def dot (e u : X → K) : K := ∑ x, e x * u x

def col (M : X → Y → K) (y : Y) : X → K := fun x => M x y

def contract (M : X → Y → K) (e : X → K) : Y → K :=
  fun y => dot e (col M y)

def outer (u : X → K) (v : Y → K) : X → Y → K := fun x y => u x * v y

def silent (E : Tests K X) (t : ℕ) (u : X → K) : Prop :=
  ∀ i, i < t → ∀ e, E i e → dot e u = 0

def hidden (E : Tests K X) (F : Tests K Y) (t : ℕ) (M : X → Y → K) : Prop :=
  ∀ i j, i + j < t → ∀ e, E i e → ∀ f, F j f → dot f (contract M e) = 0

variable {E : Tests K X} {F : Tests K Y} {t i j : ℕ}
  {M N : X → Y → K} {u : X → K} {v : Y → K}

theorem dot_outer (e : X → K) (f : Y → K) :
    dot f (contract (outer u v) e) = dot e u * dot f v := by
  unfold dot contract col outer
  simp only [dot]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  simp only [← mul_assoc, ← Finset.sum_mul]
  rw [mul_comm (f y), mul_assoc]

theorem hidden_outer (hu : silent E i u) (hv : silent F j v) (h : i + j = t) :
    hidden E F t (outer u v) := by
  intro a b hab e he f hf
  rw [dot_outer]
  by_cases ha : a < i
  · rw [hu a ha e he, zero_mul]
  · rw [hv b (by omega) f hf, mul_zero]

theorem hidden_zero : hidden E F t 0 := by
  intro a b hab e he f hf
  simp [dot, contract, col]

theorem hidden_sub (hM : hidden E F t M) (hN : hidden E F t N) :
    hidden E F t (M - N) := by
  intro a b hab e he f hf
  have h : dot f (contract (M - N) e) = dot f (contract M e) - dot f (contract N e) := by
    simp only [dot, contract, col, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [h, hM a b hab e he f hf, hN a b hab e he f hf, sub_zero]

theorem dot_pick (x : X) [DecidableEq X] (u : X → K) :
    dot (fun z => if z = x then 1 else 0) u = u x := by
  simp [dot, ite_mul]

theorem nonzero_at {A B : Type*} [Zero B] {f : A → B} (h : f ≠ 0) : ∃ a, f a ≠ 0 := by
  by_contra! hn
  exact h (funext hn)

/-- The first detecting grade, with point tests supplied at the cap t. -/
theorem first_detection (hM : hidden E F t M) (hne : M ≠ 0) :
    ∃ i ≤ t, ∃ e, contract M e ≠ 0 ∧ silent F (t - i) (contract M e) ∧
      ∀ y, silent E i (col M y) := by
  classical
  let P := fun i => ∃ e, (i = t ∨ E i e) ∧ contract M e ≠ 0
  have ht : P t := by
    obtain ⟨x,hx⟩ := nonzero_at hne
    obtain ⟨y,hy⟩ := nonzero_at hx
    refine ⟨(fun z => if z = x then 1 else 0), Or.inl rfl, ?_⟩
    intro h
    have hh := congrFun h y
    unfold contract at hh
    rw [dot_pick] at hh
    exact hy hh
  have hP : ∃ i, P i := ⟨t, ht⟩
  let i := Nat.find hP
  have hi : i ≤ t := Nat.find_min' hP ht
  obtain ⟨e,he,hv⟩ := Nat.find_spec hP
  refine ⟨i, hi, e, hv, ?_, ?_⟩
  · intro j hj f hf
    change i = t ∨ E i e at he
    exact hM i j (by omega) e (he.resolve_left (by omega)) f hf
  · intro y a ha f hf
    have hz : contract M f = 0 := by
      by_contra h
      exact Nat.find_min hP ha ⟨f, Or.inr hf, h⟩
    exact congrFun hz y

noncomputable section
open Classical

def supp {A : Type*} [Zero A] (g : X → A) : Finset X :=
  Finset.univ.filter (fun x => g x ≠ 0)

@[simp] theorem mem_supp {A : Type*} [Zero A] (g : X → A) (x : X) :
    x ∈ supp g ↔ g x ≠ 0 := by simp [supp]

def wt {A : Type*} [Zero A] (g : X → A) : ℕ := (supp g).card

theorem wt_pos {A : Type*} [Zero A] {g : X → A} (h : g ≠ 0) : 0 < wt g := by
  obtain ⟨x,hx⟩ := nonzero_at h
  exact Finset.card_pos.mpr ⟨x, (mem_supp _ _).mpr hx⟩

def rectWt (M : X → Y → K) : ℕ := ∑ y, wt (col M y)

omit [Fintype X] [Fintype Y] in
theorem outer_ne (hu : u ≠ 0) (hv : v ≠ 0) : outer u v ≠ 0 := by
  obtain ⟨x,hx⟩ := nonzero_at hu
  obtain ⟨y,hy⟩ := nonzero_at hv
  exact fun h => mul_ne_zero hx hy (congrFun (congrFun h x) y)

theorem wt_outer (u : X → K) (v : Y → K) :
    rectWt (outer u v) = wt u * wt v := by
  have aux (y : Y) : wt (col (outer u v) y) = if v y ≠ 0 then wt u else 0 := by
    by_cases h : v y = 0 <;> simp [wt, supp, col, outer, h]
  unfold rectWt
  simp_rw [aux]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  rfl

omit [Fintype Y] in
theorem col_ne_of_detection {e : X → K} {y : Y}
    (h : contract M e y ≠ 0) : col M y ≠ 0 := by
  intro hc
  exact h (by simp [contract, hc, dot])

/-- A weighted support bound usable with arbitrary legal column supports. -/
theorem weighted_bound (hM : hidden E F t M) (hne : M ≠ 0)
    (price : ℕ → Y → ℕ)
    (hp : ∀ i y, silent E i (col M y) → col M y ≠ 0 → price i y ≤ wt (col M y)) :
    ∃ i ≤ t, ∃ v, silent F (t-i) v ∧ v ≠ 0 ∧
      (∑ y ∈ supp v, price i y) ≤ rectWt M := by
  obtain ⟨i,hi,e,hv,hF,hE⟩ := first_detection hM hne
  refine ⟨i,hi,contract M e,hF,hv,?_⟩
  calc
    _ ≤ ∑ y ∈ supp (contract M e), wt (col M y) := by
      apply Finset.sum_le_sum
      intro y hy
      exact hp i y (hE y) (col_ne_of_detection ((mem_supp _ _).mp hy))
    _ ≤ rectWt M := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

/-- Every nonzero hidden tensor has an allowed product of no larger weight. -/
theorem product_witness (hM : hidden E F t M) (hne : M ≠ 0) :
    ∃ i ≤ t, ∃ u v, silent E i u ∧ u ≠ 0 ∧ silent F (t-i) v ∧ v ≠ 0 ∧
      wt u * wt v ≤ rectWt M := by
  obtain ⟨i,hi,e,hv,hF,hE⟩ := first_detection hM hne
  let w := contract M e
  have hw : (supp w).Nonempty := Finset.card_pos.mp (wt_pos hv)
  obtain ⟨y,hy,hymin⟩ := Finset.exists_min_image (supp w) (fun y => wt (col M y)) hw
  refine ⟨i,hi,col M y,w,hE y,col_ne_of_detection ((mem_supp _ _).mp hy),hF,hv,?_⟩
  calc
    _ = ∑ _z ∈ supp w, wt (col M y) := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
      rfl
    _ ≤ ∑ z ∈ supp w, wt (col M z) := Finset.sum_le_sum hymin
    _ ≤ rectWt M :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

def distance (E : Tests K X) (i : ℕ) : ℕ∞ :=
  ⨅ u : {u : X → K // silent E i u ∧ u ≠ 0}, (wt u.val : ℕ∞)

def rectDistance (E : Tests K X) (F : Tests K Y) (t : ℕ) : ℕ∞ :=
  ⨅ M : {M : X → Y → K // hidden E F t M ∧ M ≠ 0}, (rectWt M.val : ℕ∞)

theorem distance_ne_zero : distance E i ≠ 0 := by
  unfold distance
  intro h
  obtain ⟨u,hu⟩ := ENat.iInf_eq_zero.mp h
  exact (Nat.ne_of_gt (wt_pos u.property.2)) (by simpa using hu)

theorem distance_top_iff :
    distance E i = ⊤ ↔ ∀ u, silent E i u → u = 0 := by
  constructor
  · intro h u hu
    by_contra hn
    have hl : distance E i ≤ (wt u : ℕ∞) :=
      iInf_le (fun w : {w : X → K // silent E i w ∧ w ≠ 0} => (wt w.val : ℕ∞)) ⟨u,hu,hn⟩
    rw [h] at hl
    exact (not_le.mpr (ENat.natCast_lt_top _)) hl
  · intro h
    apply top_unique
    apply le_iInf
    intro u
    exact False.elim (u.property.2 (h u.val u.property.1))

theorem rectDistance_le (hi : i ≤ t) :
    rectDistance E F t ≤ distance E i * distance F (t-i) := by
  have hd := distance_ne_zero (E := F) (i := t-i)
  unfold distance at hd ⊢
  rw [ENat.iInf_mul_of_ne hd]
  apply le_iInf
  intro u
  have hu : (wt u.val : ℕ∞) ≠ 0 := by simpa using (Nat.ne_of_gt (wt_pos u.property.2))
  rw [ENat.mul_iInf_of_ne hu]
  apply le_iInf
  intro v
  let A : {M : X → Y → K // hidden E F t M ∧ M ≠ 0} :=
    ⟨outer u.val v.val, hidden_outer u.property.1 v.property.1 (by omega),
      outer_ne u.property.2 v.property.2⟩
  unfold rectDistance
  apply iInf_le_of_le A
  change (rectWt (outer u.val v.val) : ℕ∞) ≤ _
  rw [wt_outer, Nat.cast_mul]

/-- Exact minimum support with the empty nonzero spectrum valued at infinity. -/
theorem distance_formula (E : Tests K X) (F : Tests K Y) (t : ℕ) :
    rectDistance E F t =
      ⨅ i : Fin (t+1), distance E i.val * distance F (t-i.val) := by
  apply le_antisymm
  · exact le_iInf (fun i => rectDistance_le (Nat.le_of_lt_succ i.isLt))
  unfold rectDistance
  apply le_iInf
  intro A
  obtain ⟨i,hi,u,v,hu,hnu,hv,hnv,hwt⟩ := product_witness A.property.1 A.property.2
  apply iInf_le_of_le (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (t+1))
  have hdu : distance E i ≤ (wt u : ℕ∞) :=
    iInf_le (fun w : {w : X → K // silent E i w ∧ w ≠ 0} => (wt w.val : ℕ∞)) ⟨u,hu,hnu⟩
  have hdv : distance F (t-i) ≤ (wt v : ℕ∞) :=
    iInf_le (fun w : {w : Y → K // silent F (t-i) w ∧ w ≠ 0} => (wt w.val : ℕ∞)) ⟨v,hv,hnv⟩
  exact (mul_le_mul' hdu hdv).trans (by rw [← Nat.cast_mul]; exact ENat.natCast_le_natCast.mpr hwt)

def permitted (E : Tests K X) (F : Tests K Y) (t : ℕ) (P : X → Y → K) : Prop :=
  ∃ i ≤ t, ∃ u v, silent E i u ∧ silent F (t-i) v ∧ P = outer u v

theorem hidden_add (hM : hidden E F t M) (hN : hidden E F t N) :
    hidden E F t (M + N) := by
  intro a b hab e he f hf
  have h : dot f (contract (M + N) e) = dot f (contract M e) + dot f (contract N e) := by
    simp only [dot, contract, col, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [h, hM a b hab e he f hf, hN a b hab e he f hf, add_zero]

theorem permitted_hidden (h : permitted E F t M) : hidden E F t M := by
  obtain ⟨i, hi, u, v, hu, hv, rfl⟩ := h
  exact hidden_outer hu hv (by omega)

theorem elimination_step (hM : hidden E F t M) (hne : M ≠ 0) :
    ∃ P, permitted E F t P ∧ wt (col (M - P)) < wt (col M) := by
  obtain ⟨i, hi, e, hw, hF, hE⟩ := first_detection hM hne
  let w := contract M e
  obtain ⟨y, hy⟩ := nonzero_at hw
  change w y ≠ 0 at hy
  let v := fun z => w z * (w y)⁻¹
  let P := outer (col M y) v
  have hv : silent F (t-i) v := by
    intro j hj f hf
    have hz : dot f w = 0 := hF j hj f hf
    change (∑ z, f z * (w z * (w y)⁻¹)) = 0
    simp only [← mul_assoc, ← Finset.sum_mul]
    exact (congrArg (fun a => a * (w y)⁻¹) hz).trans (zero_mul _)
  refine ⟨P, ⟨i,hi,col M y,v,hE y,hv,rfl⟩, Finset.card_lt_card ⟨?_,?_⟩⟩
  · intro z hz
    rw [mem_supp] at hz ⊢
    intro hc
    have hwz : w z = 0 := by simp [w, contract, hc, dot]
    apply hz
    funext x
    have hx : M x z = 0 := congrFun hc x
    simp [P, col, outer, v, hwz, hx]
  · intro h
    have hnecol : col M y ≠ 0 := col_ne_of_detection hy
    have hh := (mem_supp _ _).mp (h ((mem_supp _ _).mpr hnecol))
    apply hh
    funext x
    simp [P, col, outer, v, mul_inv_cancel₀ hy]

/-- Pivot elimination gives a list no longer than the initial number of nonzero columns. -/
theorem decomposition (hM : hidden E F t M) :
    ∃ L : List (X → Y → K), (∀ P ∈ L, permitted E F t P) ∧
      M = L.sum ∧ L.length ≤ wt (col M) := by
  have aux : ∀ n : ℕ, ∀ A : X → Y → K, hidden E F t A → wt (col A) ≤ n →
      ∃ L : List (X → Y → K), (∀ P ∈ L, permitted E F t P) ∧
        A = L.sum ∧ L.length ≤ n := by
    intro n
    induction n with
    | zero =>
      intro A ha hsize
      have hz : A = 0 := by
        by_contra hne
        obtain ⟨P,_,hlt⟩ := elimination_step ha hne
        omega
      exact ⟨[], by simp, by simpa using hz, le_rfl⟩
    | succ n ih =>
      intro A ha hsize
      by_cases hz : A = 0
      · exact ⟨[], by simp, by simpa using hz, Nat.zero_le _⟩
      obtain ⟨P,hP,hlt⟩ := elimination_step ha hz
      obtain ⟨L,hL,heq,hlen⟩ := ih (A - P) (hidden_sub ha (permitted_hidden hP)) (by omega)
      refine ⟨P :: L, ?_, ?_, ?_⟩
      · intro Q hQ
        rcases List.mem_cons.mp hQ with rfl | hQ
        · exact hP
        · exact hL Q hQ
      · rw [List.sum_cons, ← heq, add_comm, sub_add_cancel]
      · rw [List.length_cons]
        exact Nat.succ_le_succ hlen
  exact aux (wt (col M)) M hM le_rfl

/-- The hidden space is exactly the sum of the permitted tensor product spaces. -/
theorem hidden_iff_sum :
    hidden E F t M ↔
    ∃ L : List (X → Y → K), (∀ P ∈ L, permitted E F t P) ∧ M = L.sum := by
  constructor
  · intro hm
    obtain ⟨L,hL,hEq,_⟩ := decomposition hm
    exact ⟨L,hL,hEq⟩
  rintro ⟨L,hL,rfl⟩
  induction L with
  | nil => exact hidden_zero
  | cons P L ih =>
    rw [List.sum_cons]
    exact hidden_add (permitted_hidden (hL P List.mem_cons_self))
      (ih (fun Q hQ => hL Q (List.mem_cons_of_mem _ hQ)))

theorem dot_swap (M : X → Y → K) (e : X → K) (f : Y → K) :
    dot f (contract M e) = dot e (contract (fun y x => M x y) f) := by
  simp only [dot, contract, col, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [mul_left_comm]

/-- Complete tests at grades a and b suffice. They need not first become full there. -/
theorem top_layer {a b : ℕ} (ha : ∀ e, E a e) (hb : ∀ f, F b f) :
    hidden E F (a+b) M ↔
      (∀ y, silent E a (col M y)) ∧ (∀ x, silent F b (M x)) := by
  constructor
  · intro h
    constructor
    · intro y i hi e he
      let f : Y → K := fun z => if z = y then 1 else 0
      have hz := h i b (by omega) e he f (hb f)
      unfold f at hz
      rw [dot_pick] at hz
      exact hz
    · intro x j hj f hf
      let e : X → K := fun z => if z = x then 1 else 0
      have hz := h a j (by omega) e (ha e) f hf
      unfold e at hz
      rw [dot_swap, dot_pick] at hz
      exact hz
  · rintro ⟨hcol,hrow⟩ i j hij e he f hf
    by_cases hi : i < a
    · have hc : contract M e = 0 := funext (fun y => hcol y i hi e he)
      simp [hc,dot]
    · have hc : contract (fun y x => M x y) f = 0 :=
        funext (fun x => hrow x j (by omega) f hf)
      rw [dot_swap, hc]
      simp [dot]

theorem silent_lin {a : ℕ} {p q : X → K}
    (hp : silent E a p) (hq : silent E a q) (z : K) :
    silent E a (fun x => p x - q x * z) := by
  intro i hi e he
  have h₁ := hp i hi e he
  have h₂ := hq i hi e he
  unfold dot at h₁ h₂ ⊢
  simp only [mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [h₁, h₂, zero_mul, sub_zero]

theorem silent_scale {a : ℕ} (hu : silent E a u) (z : K) :
    silent E a (fun x => u x * z) := by
  intro i hi e he
  have h := hu i hi e he
  unfold dot at h ⊢
  simp only [← mul_assoc, ← Finset.sum_mul]
  rw [h, zero_mul]

/-- In the terminal layer, a nonzero tensor reaching the product lower bound
must have rank one. Thus its support is a single rectangle. -/
theorem rigid_top {a b m n : ℕ}
    (ha : ∀ e, E a e) (hb : ∀ f, F b f)
    (hM : hidden E F (a+b) M) (hne : M ≠ 0)
    (hp : 0 < m)
    (hu : ∀ u, silent E a u → u ≠ 0 → m ≤ wt u)
    (hv : ∀ v, silent F b v → v ≠ 0 → n ≤ wt v)
    (hcost : rectWt M ≤ m * n) :
    ∃ u v, silent E a u ∧ silent F b v ∧ M = outer u v := by
  obtain ⟨hcol,hrow⟩ := (top_layer ha hb).mp hM
  have hwidth : (supp (col M)).card ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ hp
    calc
      _ = ∑ _y ∈ supp (col M), m := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ y ∈ supp (col M), wt (col M y) := by
        apply Finset.sum_le_sum
        exact fun y hy => hu _ (hcol y) ((mem_supp _ _).mp hy)
      _ ≤ rectWt M :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ _ := hcost
  obtain ⟨x₀,hx⟩ := nonzero_at hne
  obtain ⟨y₀,hy⟩ := nonzero_at hx
  have hy₀ : y₀ ∈ supp (col M) :=
    (mem_supp _ _).mpr (fun h => hy (congrFun h x₀))
  let u := fun x => M x y₀ * (M x₀ y₀)⁻¹
  refine ⟨u,M x₀,silent_scale (hcol y₀) _,hrow x₀,?_⟩
  funext x
  let w := fun y => M x y - M x₀ y * u x
  have hw₀ : w y₀ = 0 := by
    unfold w u
    rw [mul_comm (M x₀ y₀), mul_assoc, inv_mul_cancel₀ hy, mul_one, sub_self]
  have hw : w = 0 := by
    by_contra hwne
    have hlt : supp w ⊂ supp (col M) := by
      constructor
      · intro y h
        rw [mem_supp] at h ⊢
        intro hz
        have h₁ : M x y = 0 := congrFun hz x
        have h₂ : M x₀ y = 0 := congrFun hz x₀
        apply h
        simp [w,h₁,h₂]
      · intro h
        exact ((mem_supp _ _).mp (h hy₀)) hw₀
    have hsmall : wt w < n := lt_of_lt_of_le (Finset.card_lt_card hlt) hwidth
    exact (not_le.mpr hsmall) (hv w (silent_lin (hrow x) (hrow x₀) (u x)) hwne)
  funext y
  have eq : M x y - M x₀ y * u x = 0 := congrFun hw y
  exact (sub_eq_zero.mp eq).trans (mul_comm _ _)

end

#print axioms distance_formula
#print axioms product_witness
#print axioms weighted_bound
#print axioms hidden_iff_sum
#print axioms decomposition
#print axioms top_layer
#print axioms rigid_top

end Gnomon

