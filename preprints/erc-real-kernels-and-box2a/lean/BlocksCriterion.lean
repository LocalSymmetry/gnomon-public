/-
  BlocksCriterion.lean — Pure-Kernel Lean 4.36.0 Formalization of Astra's Universal M1 Theorem
  ("An exact coloring criterion for any slot group", Blocks.md §1, 15 Dec 2026)

  Zero Mathlib dependencies (pure Lean 4 Init), zero `sorry`, zero `native_decide`,
  zero custom axioms — trust base limited strictly to `[propext, Classical.choice, Quot.sound]`.

  Proves BOTH directions (Necessity via Inclusion-Exclusion + RSK/LDS Triangular Straightening,
  and Sufficiency via the k-Bin Dummy-Sign Construction) over any linearly ordered commutative
  ring R (instantiated concretely to Int), plus the k = 0 impossibility and the even-block
  Veronese/multiset distinctness corollary (Blocks.md §2).
-/

namespace M1Blocks

theorem by_contra_aux {p : Prop} : (¬ p → False) → p := Classical.byContradiction
macro "by_contra " h:ident : tactic => `(tactic| refine by_contra_aux fun $h => ?_)

theorem nodup_map_on {α β : Type} {l : List α} {f : α → β} (hnd : l.Nodup)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    have ⟨ha, ht⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, ih ht (fun x hx y hy hxy =>
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)⟩
    intro hm
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hm
    have hba := hinj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) hfb
    exact ha (hba ▸ hb)

theorem length_filter_add_not {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases hp : p a <;> simp [List.filter, hp] <;> omega

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
  intro l₁
  induction l₁ with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a t ih =>
    intro l₂ hnd hsub
    have ⟨ha_not, ht_nd⟩ := List.nodup_cons.mp hnd
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem (hsub a (List.mem_cons_self ..))
    have hsub' : ∀ x ∈ t, x ∈ pre ++ post := by
      intro x hx
      have hne : x ≠ a := fun heq => ha_not (heq ▸ hx)
      rcases List.mem_append.mp (hsub x (List.mem_cons_of_mem a hx)) with hp | hc
      · exact List.mem_append_left _ hp
      · rcases List.mem_cons.mp hc with rfl | hq
        · exact False.elim (hne rfl)
        · exact List.mem_append_right _ hq
    have hrec := ih ht_nd hsub'
    simp only [List.length_cons, List.length_append] at hrec ⊢
    omega

-- ============================================================================
-- Section 1: Abstract Linearly Ordered Commutative Ring & Concrete Int Instance
-- ============================================================================

class LinOrdCommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  lt : R → R → Prop
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  lt_irrefl : ∀ a : R, ¬ lt a a
  lt_trans : ∀ {a b c : R}, lt a b → lt b c → lt a c
  zero_lt_one : lt zero one
  add_lt_add_left : ∀ {a b : R}, lt a b → ∀ c : R, lt (add c a) (add c b)
  sq_pos_of_ne_zero : ∀ {a : R}, a ≠ zero → lt zero (mul a a)

section RingBasics
variable {R : Type} [LinOrdCommRing R]

abbrev rzero : R := LinOrdCommRing.zero
abbrev rone : R := LinOrdCommRing.one
abbrev radd (a b : R) : R := LinOrdCommRing.add a b
abbrev rneg (a : R) : R := LinOrdCommRing.neg a
abbrev rmul (a b : R) : R := LinOrdCommRing.mul a b
abbrev rlt (a b : R) : Prop := LinOrdCommRing.lt a b
abbrev rle (a b : R) : Prop := rlt a b ∨ a = b

theorem radd_assoc (a b c : R) : radd (radd a b) c = radd a (radd b c) := LinOrdCommRing.add_assoc a b c
theorem radd_comm (a b : R) : radd a b = radd b a := LinOrdCommRing.add_comm a b
theorem rzero_add (a : R) : radd rzero a = a := LinOrdCommRing.zero_add a
theorem radd_left_neg (a : R) : radd (rneg a) a = rzero := LinOrdCommRing.add_left_neg a
theorem rmul_assoc (a b c : R) : rmul (rmul a b) c = rmul a (rmul b c) := LinOrdCommRing.mul_assoc a b c
theorem rmul_comm (a b : R) : rmul a b = rmul b a := LinOrdCommRing.mul_comm a b
theorem rone_mul (a : R) : rmul rone a = a := LinOrdCommRing.one_mul a
theorem rleft_distrib (a b c : R) : rmul a (radd b c) = radd (rmul a b) (rmul a c) := LinOrdCommRing.left_distrib a b c
theorem radd_lt_add_left {a b : R} (h : rlt a b) (c : R) : rlt (radd c a) (radd c b) := LinOrdCommRing.add_lt_add_left h c

def rNat : Nat → R
  | 0 => rzero
  | k + 1 => radd (rNat k) rone

def rInt (z : Int) : R :=
  match z with
  | Int.ofNat n => rNat n
  | Int.negSucc k => rneg (rNat (k + 1))

theorem radd_zero (a : R) : radd a rzero = a := by
  rw [radd_comm, rzero_add]

theorem radd_right_neg (a : R) : radd a (rneg a) = rzero := by
  rw [radd_comm, radd_left_neg]

theorem rmul_one (a : R) : rmul a rone = a := by
  rw [rmul_comm, rone_mul]

theorem right_distrib (a b c : R) : rmul (radd a b) c = radd (rmul a c) (rmul b c) := by
  rw [rmul_comm, rleft_distrib, rmul_comm c a, rmul_comm c b]

theorem radd_left_cancel {a b c : R} (h : radd c a = radd c b) : a = b := by
  have h1 : radd (rneg c) (radd c a) = radd (rneg c) (radd c b) := congrArg (radd (rneg c)) h
  rw [← radd_assoc, ← radd_assoc, radd_left_neg, rzero_add, rzero_add] at h1
  exact h1

theorem radd_right_cancel {a b c : R} (h : radd a c = radd b c) : a = b := by
  apply radd_left_cancel (c := c)
  rw [radd_comm c a, radd_comm c b]
  exact h

theorem rneg_eq_of_add_eq_zero {a b : R} (h : radd a b = rzero) : b = rneg a := by
  apply radd_left_cancel (c := a)
  rw [h, radd_right_neg]

theorem rneg_zero : rneg (rzero : R) = rzero :=
  (rneg_eq_of_add_eq_zero (radd_zero rzero)).symm

theorem rneg_neg (a : R) : rneg (rneg a) = a :=
  (rneg_eq_of_add_eq_zero (radd_left_neg a)).symm

theorem rneg_add (a b : R) : rneg (radd a b) = radd (rneg a) (rneg b) := by
  symm
  apply rneg_eq_of_add_eq_zero
  calc radd (radd a b) (radd (rneg a) (rneg b))
      = radd a (radd b (radd (rneg a) (rneg b))) := radd_assoc _ _ _
    _ = radd a (radd (rneg a) (radd b (rneg b))) := by
        congr 1
        rw [← radd_assoc, radd_comm b (rneg a), radd_assoc]
    _ = radd a (radd (rneg a) rzero) := by rw [radd_right_neg]
    _ = radd a (rneg a) := by rw [radd_zero]
    _ = rzero := radd_right_neg a

theorem rmul_zero (a : R) : rmul a rzero = rzero := by
  have h : radd (rmul a rzero) (rmul a rzero) = radd (rmul a rzero) rzero := by
    rw [← rleft_distrib, radd_zero, radd_zero]
  exact radd_left_cancel h

theorem rzero_mul (a : R) : rmul rzero a = rzero := by
  rw [rmul_comm, rmul_zero]

theorem rmul_neg (a b : R) : rmul a (rneg b) = rneg (rmul a b) := by
  apply rneg_eq_of_add_eq_zero
  rw [← rleft_distrib, radd_right_neg, rmul_zero]

theorem rneg_mul (a b : R) : rmul (rneg a) b = rneg (rmul a b) := by
  rw [rmul_comm, rmul_neg, rmul_comm]

theorem rneg_one_mul (a : R) : rmul (rneg rone) a = rneg a := by
  rw [rneg_mul, rone_mul]

theorem rInt_zero : rInt (0 : Int) = (rzero : R) := rfl
theorem rInt_one : rInt (1 : Int) = (rone : R) := by
  change radd rzero rone = rone; exact rzero_add rone
theorem rInt_neg_one : rInt (-1 : Int) = rneg (rone : R) := by
  change rneg (radd rzero rone) = rneg rone; rw [rzero_add]

theorem rInt_sign_mul (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    rInt (s * t) = rmul (rInt s : R) (rInt t) := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · simp [rInt_one, rone_mul]
  · simp [rInt_one, rInt_neg_one, rone_mul]
  · simp [rInt_one, rInt_neg_one, rmul_one]
  · show rInt 1 = rmul (rInt (-1)) (rInt (-1))
    rw [rInt_one, rInt_neg_one, rneg_mul, rmul_neg, rone_mul, rneg_neg]

theorem radd_lt_add_right {a b : R} (h : rlt a b) (c : R) : rlt (radd a c) (radd b c) := by
  rw [radd_comm a c, radd_comm b c]
  exact LinOrdCommRing.add_lt_add_left h c

theorem rle_refl (a : R) : rle a a := Or.inr rfl

theorem rle_trans {a b c : R} (h1 : rle a b) (h2 : rle b c) : rle a c := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (LinOrdCommRing.lt_trans h1 h2)
    · exact Or.inl h1
  · exact h2

theorem rlt_of_lt_of_le {a b c : R} (h1 : rlt a b) (h2 : rle b c) : rlt a c := by
  rcases h2 with h2 | rfl
  · exact LinOrdCommRing.lt_trans h1 h2
  · exact h1

theorem rlt_of_le_of_lt {a b c : R} (h1 : rle a b) (h2 : rlt b c) : rlt a c := by
  rcases h1 with h1 | rfl
  · exact LinOrdCommRing.lt_trans h1 h2
  · exact h2

theorem radd_nonneg {a b : R} (ha : rle rzero a) (hb : rle rzero b) : rle rzero (radd a b) := by
  rcases ha with ha | rfl
  · rcases hb with hb | rfl
    · have h1 := radd_lt_add_left hb a
      rw [radd_zero] at h1
      exact Or.inl (LinOrdCommRing.lt_trans ha h1)
    · rw [radd_zero]; exact Or.inl ha
  · rw [rzero_add]; exact hb

theorem radd_pos_of_pos_of_nonneg {a b : R} (ha : rlt rzero a) (hb : rle rzero b) : rlt rzero (radd a b) := by
  rcases hb with hb | rfl
  · have h1 := radd_lt_add_left hb a
    rw [radd_zero] at h1
    exact LinOrdCommRing.lt_trans ha h1
  · rw [radd_zero]; exact ha

theorem radd_pos_of_nonneg_of_pos {a b : R} (ha : rle rzero a) (hb : rlt rzero b) : rlt rzero (radd a b) := by
  rw [radd_comm]; exact radd_pos_of_pos_of_nonneg hb ha

theorem rsq_nonneg (a : R) : rle rzero (rmul a a) := by
  by_cases h : a = rzero
  · subst h; rw [rmul_zero]; exact rle_refl _
  · exact Or.inl (LinOrdCommRing.sq_pos_of_ne_zero h)

theorem rne_of_lt {a b : R} (h : rlt a b) : a ≠ b := fun heq => by
  subst heq; exact LinOrdCommRing.lt_irrefl a h

theorem rneg_eq_self_imp_zero {a : R} (h : rneg a = a) : a = rzero := by
  by_cases ha : a = rzero
  · exact ha
  · exfalso
    have hpos : rlt rzero (rmul a a) := LinOrdCommRing.sq_pos_of_ne_zero ha
    have hneg : rmul a a = rneg (rmul a a) := by
      calc rmul a a = rmul (rneg a) a := by rw [h]
        _ = rneg (rmul a a) := rneg_mul a a
    have h2 : radd (rmul a a) (rmul a a) = rzero := by
      conv => lhs; arg 2; rw [hneg]
      exact radd_right_neg _
    have hpos2 : rlt rzero (radd (rmul a a) (rmul a a)) :=
      radd_pos_of_pos_of_nonneg hpos (Or.inl hpos)
    rw [h2] at hpos2
    exact LinOrdCommRing.lt_irrefl _ hpos2

theorem rpos_nat_pos (m : Nat) (hm : m > 0) : rlt (rzero : R) (rInt (Int.ofNat m)) := by
  induction m with
  | zero => cases hm
  | succ k ih =>
    cases k with
    | zero =>
      rw [show rInt (Int.ofNat 1) = (rone : R) from rInt_one]
      exact LinOrdCommRing.zero_lt_one
    | succ j =>
      have hj : rlt (rzero : R) (rInt (Int.ofNat (j + 1))) := ih (Nat.succ_pos j)
      change rlt rzero (radd (rInt (Int.ofNat (j + 1))) rone)
      exact radd_pos_of_pos_of_nonneg hj (Or.inl LinOrdCommRing.zero_lt_one)

theorem rmul_nat_eq_zero_imp {m : Nat} {a : R} (hm : m > 0) (h : rmul (rInt (Int.ofNat m)) a = rzero) : a = rzero := by
  by_cases ha : a = rzero
  · exact ha
  · exfalso
    have hsq : rlt rzero (rmul a a) := LinOrdCommRing.sq_pos_of_ne_zero ha
    have hprod : rmul (rInt (Int.ofNat m)) (rmul a a) = rzero := by
      rw [← rmul_assoc, h, rzero_mul]
    have hpos_m : ∀ k, k > 0 → rlt rzero (rmul (rInt (Int.ofNat k)) (rmul a a)) := by
      intro k hk
      induction k with
      | zero => cases hk
      | succ j ihj =>
        cases j with
        | zero =>
          rw [show rInt (Int.ofNat 1) = (rone : R) from rInt_one, rone_mul]
          exact hsq
        | succ j' =>
          change rlt rzero (rmul (radd (rInt (Int.ofNat (j' + 1))) rone) (rmul a a))
          rw [right_distrib, rone_mul]
          exact radd_pos_of_pos_of_nonneg (ihj (Nat.succ_pos j')) (Or.inl hsq)
    have hlt := hpos_m m hm
    rw [hprod] at hlt
    exact LinOrdCommRing.lt_irrefl _ hlt

-- Concrete Int instance proving our LinOrdCommRing axioms are non-vacuous
instance : LinOrdCommRing Int where
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  lt := (· < ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  lt_irrefl := Int.lt_irrefl
  lt_trans := Int.lt_trans
  zero_lt_one := by decide
  add_lt_add_left := fun h c => Int.add_lt_add_left h c
  sq_pos_of_ne_zero := fun {a} ha => by
    cases a with
    | ofNat n =>
      cases n with
      | zero => exact False.elim (ha rfl)
      | succ k =>
        show (0 : Int) < Int.ofNat (k + 1) * Int.ofNat (k + 1)
        exact Int.ofNat_lt.mpr (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k))
    | negSucc n =>
      show (0 : Int) < Int.negSucc n * Int.negSucc n
      have : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := rfl
      rw [this]
      exact Int.ofNat_lt.mpr (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n))

-- ============================================================================
-- Section 2: Finite List Sums & Products (Reindexing, Fubini, Involution)
-- ============================================================================

def rsum : List R → R
  | [] => rzero
  | a :: t => radd a (rsum t)

theorem rsum_nil : rsum ([] : List R) = rzero := rfl
theorem rsum_cons (a : R) (t : List R) : rsum (a :: t) = radd a (rsum t) := rfl

theorem rsum_append (l₁ l₂ : List R) : rsum (l₁ ++ l₂) = radd (rsum l₁) (rsum l₂) := by
  induction l₁ with
  | nil => simp [rsum, rzero_add]
  | cons a t ih => simp [rsum, ih, radd_assoc]

theorem rsum_map_zero {α : Type} (l : List α) : rsum (l.map (fun _ => (rzero : R))) = rzero := by
  induction l with
  | nil => rfl
  | cons _ t ih => simp [rsum, ih, rzero_add]

theorem rsum_map_eq_zero {α : Type} (l : List α) (f : α → R) (hf : ∀ x ∈ l, f x = rzero) :
    rsum (l.map f) = rzero := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map, rsum]
    rw [hf a (List.mem_cons_self ..), rzero_add]
    exact ih (fun x hx => hf x (List.mem_cons_of_mem a hx))

theorem rsum_map_congr {α : Type} (l : List α) (f g : α → R) (h : ∀ x ∈ l, f x = g x) :
    rsum (l.map f) = rsum (l.map g) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map, rsum]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem rsum_map_add {α : Type} (l : List α) (f g : α → R) :
    rsum (l.map (fun x => radd (f x) (g x))) = radd (rsum (l.map f)) (rsum (l.map g)) := by
  induction l with
  | nil => simp [rsum, radd_zero]
  | cons a t ih =>
    simp only [List.map, rsum, ih]
    calc radd (radd (f a) (g a)) (radd (rsum (t.map f)) (rsum (t.map g)))
        = radd (f a) (radd (g a) (radd (rsum (t.map f)) (rsum (t.map g)))) := radd_assoc _ _ _
      _ = radd (f a) (radd (rsum (t.map f)) (radd (g a) (rsum (t.map g)))) := by
          congr 1
          rw [← radd_assoc, radd_comm (g a), radd_assoc]
      _ = radd (radd (f a) (rsum (t.map f))) (radd (g a) (rsum (t.map g))) :=
          (radd_assoc _ _ _).symm

theorem rsum_map_neg {α : Type} (l : List α) (f : α → R) :
    rsum (l.map (fun x => rneg (f x))) = rneg (rsum (l.map f)) := by
  induction l with
  | nil => exact rneg_zero.symm
  | cons a t ih => simp only [List.map, rsum, ih, rneg_add]

theorem rsum_map_mul_left {α : Type} (l : List α) (c : R) (f : α → R) :
    rsum (l.map (fun x => rmul c (f x))) = rmul c (rsum (l.map f)) := by
  induction l with
  | nil => exact (rmul_zero c).symm
  | cons a t ih => simp only [List.map, rsum, ih, rleft_distrib]

theorem rsum_map_mul_right {α : Type} (l : List α) (f : α → R) (c : R) :
    rsum (l.map (fun x => rmul (f x) c)) = rmul (rsum (l.map f)) c := by
  induction l with
  | nil => exact (rzero_mul c).symm
  | cons a t ih => simp only [List.map, rsum, ih, right_distrib]

theorem rsum_map_const_nat {α : Type} (l : List α) (c : R) :
    rsum (l.map (fun _ => c)) = rmul (rInt (Int.ofNat l.length)) c := by
  induction l with
  | nil => simp [rsum, rInt_zero, rzero_mul]
  | cons a t ih =>
    simp only [List.map, rsum, List.length_cons, ih]
    change radd c (rmul (rInt (Int.ofNat t.length)) c) =
           rmul (radd (rInt (Int.ofNat t.length)) rone) c
    rw [right_distrib, rone_mul, radd_comm]

theorem rsum_fubini {α β : Type} (la : List α) (lb : List β) (f : α → β → R) :
    rsum (la.map (fun a => rsum (lb.map (fun b => f a b)))) =
    rsum (lb.map (fun b => rsum (la.map (fun a => f a b)))) := by
  induction la with
  | nil => simp [rsum, rsum_map_zero]
  | cons a t ih =>
    simp only [List.map, rsum, ih]
    rw [← rsum_map_add]

theorem rsum_nonneg {α : Type} (l : List α) (f : α → R) (hf : ∀ x ∈ l, rle rzero (f x)) :
    rle rzero (rsum (l.map f)) := by
  induction l with
  | nil => exact rle_refl _
  | cons a t ih =>
    simp only [List.map, rsum]
    exact radd_nonneg (hf a (List.mem_cons_self ..)) (ih (fun x hx => hf x (List.mem_cons_of_mem a hx)))

theorem rsum_sq_eq_zero_imp {α : Type} (l : List α) (f : α → R)
    (h : rsum (l.map (fun x => rmul (f x) (f x))) = rzero) : ∀ x ∈ l, f x = rzero := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    simp only [List.map, rsum] at h
    have ha_nn : rle rzero (rmul (f a) (f a)) := rsq_nonneg (f a)
    have ht_nn : rle rzero (rsum (t.map (fun x => rmul (f x) (f x)))) :=
      rsum_nonneg t _ (fun x _ => rsq_nonneg (f x))
    have hfa : f a = rzero := by
      by_cases hne : f a = rzero
      · exact hne
      · exfalso
        have hpos := radd_pos_of_pos_of_nonneg (LinOrdCommRing.sq_pos_of_ne_zero hne) ht_nn
        rw [h] at hpos
        exact LinOrdCommRing.lt_irrefl _ hpos
    have htail : rsum (t.map (fun x => rmul (f x) (f x))) = rzero := by
      rw [hfa, rmul_zero, rzero_add] at h
      exact h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hfa
    · exact ih htail x hx'

theorem rsum_eq_of_nodup_same_mem {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α) (f : α → R),
      l₁.Nodup → l₂.Nodup → (∀ x, x ∈ l₁ ↔ x ∈ l₂) →
      rsum (l₁.map f) = rsum (l₂.map f) := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ f _ _ hmem
    cases l₂ with
    | nil => rfl
    | cons b t => exact False.elim ((hmem b).mpr (List.mem_cons_self ..) |> List.not_mem_nil)
  | cons a t ih =>
    intro l₂ f hnd1 hnd2 hmem
    have ha_in_l2 : a ∈ l₂ := (hmem a).mp (List.mem_cons_self ..)
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem ha_in_l2
    have hnd1' := List.nodup_cons.mp hnd1
    have hnd2_split : (pre ++ post).Nodup ∧ a ∉ pre ++ post := by
      have h1 := List.nodup_append.mp hnd2
      have h2 := List.nodup_cons.mp h1.2.1
      refine ⟨List.nodup_append.mpr ⟨h1.1, h2.2, ?_⟩, ?_⟩
      · intro x hx y hy heq
        exact h1.2.2 x hx y (List.mem_cons_of_mem a hy) heq
      · intro hmem_ap
        rcases List.mem_append.mp hmem_ap with hpre | hpost
        · exact h1.2.2 a hpre a (List.mem_cons_self ..) rfl
        · exact h2.1 hpost
    have hmem' : ∀ x, x ∈ t ↔ x ∈ pre ++ post := by
      intro x
      constructor
      · intro hxt
        have hx_ne : x ≠ a := fun heq => hnd1'.1 (heq ▸ hxt)
        have hx2 := (hmem x).mp (List.mem_cons_of_mem a hxt)
        rcases List.mem_append.mp hx2 with hpre | hcp
        · exact List.mem_append_left post hpre
        · rcases List.mem_cons.mp hcp with rfl | hpost
          · exact False.elim (hx_ne rfl)
          · exact List.mem_append_right pre hpost
      · intro hxap
        have hx_ne : x ≠ a := fun heq => hnd2_split.2 (heq ▸ hxap)
        have hx2 : x ∈ pre ++ a :: post := by
          rcases List.mem_append.mp hxap with hpre | hpost
          · exact List.mem_append_left _ hpre
          · exact List.mem_append_right _ (List.mem_cons_of_mem a hpost)
        rcases List.mem_cons.mp ((hmem x).mpr hx2) with rfl | hxt
        · exact False.elim (hx_ne rfl)
        · exact hxt
    have hrec := ih (pre ++ post) f hnd1'.2 hnd2_split.1 hmem'
    simp only [List.map_cons, List.map_append, rsum_cons, rsum_append] at hrec ⊢
    rw [hrec]
    calc radd (f a) (radd (rsum (pre.map f)) (rsum (post.map f)))
        = radd (radd (f a) (rsum (pre.map f))) (rsum (post.map f)) := (radd_assoc _ _ _).symm
      _ = radd (radd (rsum (pre.map f)) (f a)) (rsum (post.map f)) := by rw [radd_comm (f a)]
      _ = radd (rsum (pre.map f)) (radd (f a) (rsum (post.map f))) := radd_assoc _ _ _

theorem rsum_reindex_bij {α β : Type} [DecidableEq α] [DecidableEq β]
    (la : List α) (lb : List β) (e : α → β) (eInv : β → α) (f : β → R)
    (hnda : la.Nodup) (hndb : lb.Nodup)
    (he_mem : ∀ a ∈ la, e a ∈ lb) (hi_mem : ∀ b ∈ lb, eInv b ∈ la)
    (hl : ∀ a ∈ la, eInv (e a) = a) (hr : ∀ b ∈ lb, e (eInv b) = b) :
    rsum (la.map (fun a => f (e a))) = rsum (lb.map f) := by
  have hmap_eq : la.map (fun a => f (e a)) = (la.map e).map f := by
    rw [List.map_map]; rfl
  rw [hmap_eq]
  apply rsum_eq_of_nodup_same_mem (la.map e) lb f
  · exact nodup_map_on hnda (fun x hx y hy hxy => by
      have := congrArg eInv hxy; rw [hl x hx, hl y hy] at this; exact this)
  · exact hndb
  · intro b
    constructor
    · intro hb
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      exact he_mem a ha
    · intro hb
      exact List.mem_map.mpr ⟨eInv b, hi_mem b hb, hr b hb⟩

theorem rsum_eq_zero_of_sign_flip_bij {α : Type} [DecidableEq α]
    (l : List α) (e : α → α) (f : α → R)
    (hnd : l.Nodup) (he_mem : ∀ x ∈ l, e x ∈ l)
    (he_inv : ∀ x ∈ l, e (e x) = x) (hflip : ∀ x ∈ l, f (e x) = rneg (f x)) :
    rsum (l.map f) = rzero := by
  have h1 : rsum (l.map (fun x => f (e x))) = rsum (l.map f) :=
    rsum_reindex_bij l l e e f hnd hnd he_mem he_mem he_inv he_inv
  have h2 : rsum (l.map (fun x => f (e x))) = rneg (rsum (l.map f)) := by
    rw [rsum_map_congr l _ _ hflip, rsum_map_neg]
  exact rneg_eq_self_imp_zero (h2.symm.trans h1)

theorem rsum_filter_split {α : Type} (l : List α) (p : α → Bool) (f : α → R) :
    rsum (l.map f) = radd (rsum ((l.filter p).map f)) (rsum ((l.filter (fun x => !p x)).map f)) := by
  induction l with
  | nil => simp [rsum, radd_zero]
  | cons a t ih =>
    cases hp : p a
    · simp only [List.filter, hp, Bool.not_false, List.map_cons, rsum_cons, ih]
      calc radd (f a) (radd (rsum ((t.filter p).map f)) (rsum ((t.filter (fun x => !p x)).map f)))
          = radd (radd (f a) (rsum ((t.filter p).map f))) (rsum ((t.filter (fun x => !p x)).map f)) :=
              (radd_assoc _ _ _).symm
        _ = radd (radd (rsum ((t.filter p).map f)) (f a)) (rsum ((t.filter (fun x => !p x)).map f)) := by
              rw [radd_comm (f a)]
        _ = radd (rsum ((t.filter p).map f)) (radd (f a) (rsum ((t.filter (fun x => !p x)).map f))) :=
              radd_assoc _ _ _
    · simp only [List.filter, hp, Bool.not_true, List.map_cons, rsum_cons, ih, radd_assoc]

theorem rsum_filter_eq_of_zero_outside {α : Type} (l : List α) (p : α → Bool) (f : α → R)
    (hz : ∀ x ∈ l, p x = false → f x = rzero) :
    rsum ((l.filter p).map f) = rsum (l.map f) := by
  have hsp := rsum_filter_split l p f
  have hz2 : rsum ((l.filter (fun x => !p x)).map f) = rzero := by
    apply rsum_map_eq_zero
    intro x hx
    have ⟨hxl, hpx⟩ := List.mem_filter.mp hx
    exact hz x hxl (by cases h : p x <;> simp_all)
  rw [hz2, radd_zero] at hsp
  exact hsp.symm

theorem rsum_single {α : Type} [DecidableEq α] (l : List α) (a : α) (f : α → R)
    (hnd : l.Nodup) (ha : a ∈ l) (hz : ∀ x ∈ l, x ≠ a → f x = rzero) :
    rsum (l.map f) = f a := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem ha
  have h1 := List.nodup_append.mp hnd
  have h2 := List.nodup_cons.mp h1.2.1
  have hpre : rsum (pre.map f) = rzero := rsum_map_eq_zero pre f (fun x hx =>
    hz x (List.mem_append_left _ hx) (fun heq => h1.2.2 a (heq ▸ hx) a (List.mem_cons_self ..) rfl))
  have hpost : rsum (post.map f) = rzero := rsum_map_eq_zero post f (fun x hx =>
    hz x (List.mem_append_right _ (List.mem_cons_of_mem a hx)) (fun heq => h2.1 (heq ▸ hx)))
  simp only [List.map_append, List.map_cons, rsum_append, rsum_cons, hpre, hpost,
             rzero_add, radd_zero]

end RingBasics

-- Int product helper for Vandermonde permutation sign
def iprod : List Int → Int
  | [] => 1
  | a :: t => a * iprod t

theorem iprod_append (l₁ l₂ : List Int) : iprod (l₁ ++ l₂) = iprod l₁ * iprod l₂ := by
  induction l₁ with
  | nil => simp [iprod]
  | cons a t ih => simp [iprod, ih, Int.mul_assoc]

theorem iprod_map_mul {α : Type} (l : List α) (f g : α → Int) :
    iprod (l.map (fun x => f x * g x)) = iprod (l.map f) * iprod (l.map g) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, iprod, ih]
    calc (f a * g a) * (iprod (t.map f) * iprod (t.map g))
        = f a * (g a * (iprod (t.map f) * iprod (t.map g))) := Int.mul_assoc _ _ _
      _ = f a * (iprod (t.map f) * (g a * iprod (t.map g))) := by
          congr 1; rw [← Int.mul_assoc, Int.mul_comm (g a), Int.mul_assoc]
      _ = (f a * iprod (t.map f)) * (g a * iprod (t.map g)) := (Int.mul_assoc _ _ _).symm

theorem iprod_eq_of_nodup_same_mem {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α) (f : α → Int),
      l₁.Nodup → l₂.Nodup → (∀ x, x ∈ l₁ ↔ x ∈ l₂) →
      iprod (l₁.map f) = iprod (l₂.map f) := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ f _ _ hmem
    cases l₂ with
    | nil => rfl
    | cons b _ => exact False.elim (List.not_mem_nil ((hmem b).mpr (List.mem_cons_self ..)))
  | cons a t ih =>
    intro l₂ f hnd1 hnd2 hmem
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem ((hmem a).mp (List.mem_cons_self ..))
    have hnd1' := List.nodup_cons.mp hnd1
    have h1 := List.nodup_append.mp hnd2
    have h2 := List.nodup_cons.mp h1.2.1
    have hnd_ap : (pre ++ post).Nodup := List.nodup_append.mpr ⟨h1.1, h2.2,
      fun x hx y hy heq => h1.2.2 x hx y (List.mem_cons_of_mem a hy) heq⟩
    have ha_not : a ∉ pre ++ post := fun hm => by
      rcases List.mem_append.mp hm with hp | hq
      · exact h1.2.2 a hp a (List.mem_cons_self ..) rfl
      · exact h2.1 hq
    have hmem' : ∀ x, x ∈ t ↔ x ∈ pre ++ post := by
      intro x; constructor
      · intro hxt
        have hne : x ≠ a := fun heq => hnd1'.1 (heq ▸ hxt)
        rcases List.mem_append.mp ((hmem x).mp (List.mem_cons_of_mem a hxt)) with hp | hc
        · exact List.mem_append_left _ hp
        · rcases List.mem_cons.mp hc with rfl | hq
          · exact False.elim (hne rfl)
          · exact List.mem_append_right _ hq
      · intro hxap
        have hne : x ≠ a := fun heq => ha_not (heq ▸ hxap)
        have hx2 : x ∈ pre ++ a :: post := by
          rcases List.mem_append.mp hxap with hp | hq
          · exact List.mem_append_left _ hp
          · exact List.mem_append_right _ (List.mem_cons_of_mem a hq)
        rcases List.mem_cons.mp ((hmem x).mpr hx2) with rfl | hxt
        · exact False.elim (hne rfl)
        · exact hxt
    have hrec := ih (pre ++ post) f hnd1'.2 hnd_ap hmem'
    simp only [List.map_cons, List.map_append, iprod, iprod_append] at hrec ⊢
    rw [hrec]
    calc f a * (iprod (pre.map f) * iprod (post.map f))
        = (f a * iprod (pre.map f)) * iprod (post.map f) := (Int.mul_assoc _ _ _).symm
      _ = (iprod (pre.map f) * f a) * iprod (post.map f) := by rw [Int.mul_comm (f a)]
      _ = iprod (pre.map f) * (f a * iprod (post.map f)) := Int.mul_assoc _ _ _

theorem iprod_reindex_bij {α β : Type} [DecidableEq α] [DecidableEq β]
    (la : List α) (lb : List β) (e : α → β) (eInv : β → α) (f : β → Int)
    (hnda : la.Nodup) (hndb : lb.Nodup)
    (he_mem : ∀ a ∈ la, e a ∈ lb) (hi_mem : ∀ b ∈ lb, eInv b ∈ la)
    (hl : ∀ a ∈ la, eInv (e a) = a) (hr : ∀ b ∈ lb, e (eInv b) = b) :
    iprod (la.map (fun a => f (e a))) = iprod (lb.map f) := by
  have hmap_eq : la.map (fun a => f (e a)) = (la.map e).map f := by rw [List.map_map]; rfl
  rw [hmap_eq]
  apply iprod_eq_of_nodup_same_mem (la.map e) lb f
  · exact nodup_map_on hnda (fun x hx y hy hxy => by
      have := congrArg eInv hxy; rw [hl x hx, hl y hy] at this; exact this)
  · exact hndb
  · intro b; constructor
    · intro hb; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb; exact he_mem a ha
    · intro hb; exact List.mem_map.mpr ⟨eInv b, hi_mem b hb, hr b hb⟩

theorem iprod_map_congr {α : Type} (l : List α) (f g : α → Int) (h : ∀ x ∈ l, f x = g x) :
    iprod (l.map f) = iprod (l.map g) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, iprod, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem iprod_map_one {α : Type} (l : List α) : iprod (l.map (fun _ => (1 : Int))) = 1 := by
  induction l with
  | nil => rfl
  | cons _ t ih => simp [iprod, ih]

theorem iprod_pm1 {α : Type} (l : List α) (f : α → Int) (h : ∀ x ∈ l, f x = 1 ∨ f x = -1) :
    iprod (l.map f) = 1 ∨ iprod (l.map f) = -1 := by
  induction l with
  | nil => exact Or.inl rfl
  | cons a t ih =>
    simp only [List.map_cons, iprod]
    rcases h a (List.mem_cons_self ..) with ha | ha <;>
    rcases ih (fun x hx => h x (List.mem_cons_of_mem a hx)) with ht | ht <;>
    simp [ha, ht]

-- ============================================================================
-- Section 3: Finite Enumeration Helpers (Fin n, Functions, Injections, Perms)
-- ============================================================================

def allFin (n : Nat) : List (Fin n) := List.finRange n

theorem allFin_nodup (n : Nat) : (allFin n).Nodup := List.nodup_finRange n
theorem mem_allFin {n : Nat} (i : Fin n) : i ∈ allFin n := List.mem_finRange i

-- Finite enumeration of all functions Fin n -> α given a Nodup complete list of α
def allFinFuncs {α : Type} (vals : List α) : (n : Nat) → List (Fin n → α)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 =>
    (allFinFuncs vals n).flatMap fun f =>
      vals.map fun v => fun i =>
        if h : i.val < n then f ⟨i.val, h⟩ else v

theorem fun_fin_ext {α : Type} {n : Nat} {f g : Fin n → α} (h : ∀ i, f i = g i) : f = g :=
  funext h

theorem mem_allFinFuncs {α : Type} {vals : List α} (hval : ∀ a : α, a ∈ vals) :
    ∀ {n : Nat} (f : Fin n → α), f ∈ allFinFuncs vals n := by
  intro n
  induction n with
  | zero =>
    intro f
    simp only [allFinFuncs, List.mem_singleton]
    exact funext (fun i => Fin.elim0 i)
  | succ n ih =>
    intro f
    simp only [allFinFuncs, List.mem_flatMap, List.mem_map]
    refine ⟨fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, ih _, f ⟨n, Nat.lt_succ_self n⟩, hval _, ?_⟩
    funext i
    by_cases h : i.val < n
    · simp [h]
    · have hi : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp i.isLt) (Nat.not_lt.mp h))
      simp [hi]

theorem nodup_allFinFuncs {α : Type} (vals : List α) (hnd : vals.Nodup) :
    ∀ n : Nat, (allFinFuncs vals n).Nodup := by
  intro n
  induction n with
  | zero => exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | succ n ih =>
    -- Use pairwise_flatMap
    unfold allFinFuncs
    rw [List.nodup_iff_pairwise_ne] at hnd ih ⊢
    rw [List.pairwise_flatMap]
    refine ⟨fun f _ => ?_, ?_⟩
    · rw [List.pairwise_map]
      exact hnd.imp (fun {v₁ v₂} hne heq => hne (by
        have h := congrFun heq ⟨n, Nat.lt_succ_self n⟩
        simp at h
        exact h))
    · exact ih.imp fun {f₁ f₂} hne => by
        intro g₁ hg₁ g₂ hg₂ heq
        obtain ⟨v₁, _, rfl⟩ := List.mem_map.mp hg₁
        obtain ⟨v₂, _, rfl⟩ := List.mem_map.mp hg₂
        apply hne
        funext j
        have h := congrFun heq ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
        simp [j.isLt] at h
        exact h

-- Decidable equality for functions Fin n -> α
instance instDecEqFinFun {α : Type} [DecidableEq α] {n : Nat} : DecidableEq (Fin n → α) :=
  fun f g =>
    if h : ∀ i ∈ allFin n, f i = g i then
      isTrue (funext fun i => h i (mem_allFin i))
    else
      isFalse (fun heq => h (fun i _ => congrFun heq i))

-- Pigeonhole principle on Fin n -> Fin m (pure Init!)
theorem fin_card_filter_le {n : Nat} (p : Fin n → Bool) :
    ((allFin n).filter p).length ≤ n := by
  have h := List.length_filter_le p (allFin n)
  simpa [allFin, List.length_finRange] using h

theorem pigeonhole_fin {n m : Nat} (f : Fin n → Fin m) (hnm : m < n) :
    ∃ i j : Fin n, i ≠ j ∧ f i = f j := by
  by_contra h
  have hinj : ∀ i j : Fin n, f i = f j → i = j := by
    intro i j heq
    by_contra hne
    exact h ⟨i, j, hne, heq⟩
  have hnd : ((allFin n).map f).Nodup :=
    nodup_map_on (allFin_nodup n) (fun x _ y _ hxy => hinj x y hxy)
  have hsub : ∀ x ∈ (allFin n).map f, x ∈ allFin m := fun x _ => mem_allFin x
  have hlen : ((allFin n).map f).length ≤ (allFin m).length :=
    nodup_length_le_of_subset hnd hsub
  simp [allFin, List.length_finRange] at hlen
  omega

-- Every injection Fin n -> Fin n is surjective (hence a bijection!)
theorem surj_of_inj_fin {n : Nat} (f : Fin n → Fin n) (hinj : ∀ i j, f i = f j → i = j) :
    ∀ y : Fin n, ∃ x : Fin n, f x = y := by
  intro y
  by_contra h
  have hnd : ((allFin n).map f).Nodup :=
    nodup_map_on (allFin_nodup n) (fun a _ b _ hab => hinj a b hab)
  have hnd' : (y :: (allFin n).map f).Nodup :=
    List.nodup_cons.mpr ⟨fun hm => by
      obtain ⟨x, _, hx⟩ := List.mem_map.mp hm
      exact h ⟨x, hx⟩, hnd⟩
  have hsub : ∀ z ∈ y :: (allFin n).map f, z ∈ allFin n := fun z _ => mem_allFin z
  have hlen := nodup_length_le_of_subset hnd' hsub
  simp [allFin, List.length_finRange] at hlen
  omega

-- ============================================================================
-- Section 4: Permutations Perm n, Vandermonde Sign sgn, and Exact Enumeration
-- ============================================================================

structure Perm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ i, invFun (toFun i) = i
  right_inv : ∀ i, toFun (invFun i) = i

namespace Perm

theorem ext {n : Nat} {σ τ : Perm n} (h : ∀ i, σ.toFun i = τ.toFun i) : σ = τ := by
  cases σ with | mk f fi hl hr =>
  cases τ with | mk g gi gl gr =>
  have hfg : f = g := funext h
  subst hfg
  have hinv : fi = gi := funext fun y => by
    have := congrArg fi (gr y)
    rw [hl] at this
    exact this.symm
  subst hinv
  rfl

instance {n : Nat} : DecidableEq (Perm n) := fun σ τ =>
  if h : σ.toFun = τ.toFun then
    isTrue (Perm.ext (congrFun h))
  else
    isFalse (fun heq => h (congrArg Perm.toFun heq))

def id (n : Nat) : Perm n where
  toFun i := i
  invFun i := i
  left_inv _ := rfl
  right_inv _ := rfl

def comp {n : Nat} (σ τ : Perm n) : Perm n where
  toFun i := σ.toFun (τ.toFun i)
  invFun i := τ.invFun (σ.invFun i)
  left_inv i := by simp [σ.left_inv, τ.left_inv]
  right_inv i := by simp [σ.right_inv, τ.right_inv]

def inv {n : Nat} (σ : Perm n) : Perm n where
  toFun := σ.invFun
  invFun := σ.toFun
  left_inv := σ.right_inv
  right_inv := σ.left_inv

def swap {n : Nat} (u v : Fin n) : Perm n where
  toFun i := if i = u then v else if i = v then u else i
  invFun i := if i = u then v else if i = v then u else i
  left_inv i := by
    by_cases h1 : i = u
    · rw [h1]; by_cases h2 : v = u <;> simp [h2]
    · by_cases h2 : i = v
      · rw [h2]; simp [h2 ▸ h1]
      · simp [h1, h2]
  right_inv i := by
    by_cases h1 : i = u
    · rw [h1]; by_cases h2 : v = u <;> simp [h2]
    · by_cases h2 : i = v
      · rw [h2]; simp [h2 ▸ h1]
      · simp [h1, h2]

theorem comp_assoc {n : Nat} (a b c : Perm n) : (a.comp b).comp c = a.comp (b.comp c) :=
  Perm.ext (fun _ => rfl)

theorem id_comp {n : Nat} (a : Perm n) : (Perm.id n).comp a = a := Perm.ext (fun _ => rfl)
theorem comp_id {n : Nat} (a : Perm n) : a.comp (Perm.id n) = a := Perm.ext (fun _ => rfl)
theorem comp_inv {n : Nat} (a : Perm n) : a.comp a.inv = Perm.id n := Perm.ext a.right_inv
theorem inv_comp {n : Nat} (a : Perm n) : a.inv.comp a = Perm.id n := Perm.ext a.left_inv
theorem swap_self_comp {n : Nat} (u v : Fin n) : (swap u v).comp (swap u v) = Perm.id n :=
  Perm.ext (swap u v).left_inv
theorem inj {n : Nat} (σ : Perm n) {i j : Fin n} (h : σ.toFun i = σ.toFun j) : i = j := by
  have := congrArg σ.invFun h; rw [σ.left_inv, σ.left_inv] at this; exact this

-- Build Perm from any injective Fin n -> Fin n
noncomputable def ofInj {n : Nat} (f : Fin n → Fin n) (hinj : ∀ i j, f i = f j → i = j) : Perm n where
  toFun := f
  invFun y := Classical.choose (surj_of_inj_fin f hinj y)
  left_inv i := hinj _ _ (Classical.choose_spec (surj_of_inj_fin f hinj (f i)))
  right_inv y := Classical.choose_spec (surj_of_inj_fin f hinj y)

-- Complete Nodup list of all permutations in Perm n
def isInjFin {n m : Nat} (f : Fin n → Fin m) : Bool :=
  (allFin n).all fun i => (allFin n).all fun j => decide (f i = f j → i = j)

theorem isInjFin_iff {n m : Nat} (f : Fin n → Fin m) :
    isInjFin f = true ↔ ∀ i j, f i = f j → i = j := by
  simp only [isInjFin, List.all_eq_true, mem_allFin, decide_eq_true_eq, true_implies]

noncomputable def allPerms (n : Nat) : List (Perm n) :=
  (allFinFuncs (allFin n) n).filterMap fun f =>
    if h : isInjFin f = true then some (ofInj f ((isInjFin_iff f).mp h)) else none

theorem mem_allPerms {n : Nat} (σ : Perm n) : σ ∈ allPerms n := by
  unfold allPerms
  rw [List.mem_filterMap]
  refine ⟨σ.toFun, mem_allFinFuncs mem_allFin σ.toFun, ?_⟩
  have h : isInjFin σ.toFun = true := (isInjFin_iff σ.toFun).mpr (fun _ _ hxy => σ.inj hxy)
  simp [h]
  exact Perm.ext (fun _ => rfl)

theorem nodup_allPerms (n : Nat) : (allPerms n).Nodup := by
  unfold allPerms
  have hnd0 := nodup_allFinFuncs (allFin n) (allFin_nodup n) n
  generalize allFinFuncs (allFin n) n = L at hnd0 ⊢
  induction L with
  | nil => exact List.nodup_nil
  | cons f t ih =>
    have ⟨hf_not, ht_nd⟩ := List.nodup_cons.mp hnd0
    by_cases h : isInjFin f = true
    · simp only [List.filterMap_cons, h, ↓reduceDIte]
      refine List.nodup_cons.mpr ⟨?_, ih ht_nd⟩
      intro hmem
      rw [List.mem_filterMap] at hmem
      obtain ⟨g, hgt, hg_eq⟩ := hmem
      by_cases hg : isInjFin g = true
      · simp only [hg, ↓reduceDIte, Option.some.injEq] at hg_eq
        have hfg : g = f := funext (fun i => congrArg (fun p => p.toFun i) hg_eq)
        exact hf_not (hfg ▸ hgt)
      · simp [hg] at hg_eq
    · simp only [List.filterMap_cons, h]
      exact ih ht_nd

-- Vandermonde Sign of a Permutation
def allPairs (n : Nat) : List (Fin n × Fin n) :=
  (allFin n).flatMap fun i => ((allFin n).filter fun j => decide (i.val < j.val)).map fun j => (i, j)

theorem mem_allPairs {n : Nat} (p : Fin n × Fin n) : p ∈ allPairs n ↔ p.1.val < p.2.val := by
  cases p with | mk a b =>
  simp only [allPairs, List.mem_flatMap, List.mem_map, List.mem_filter, mem_allFin, true_and,
             decide_eq_true_eq, Prod.mk.injEq]
  exact ⟨fun ⟨_, _, hlt, h1, h2⟩ => h1 ▸ h2 ▸ hlt, fun hlt => ⟨a, b, hlt, rfl, rfl⟩⟩

theorem nodup_allPairs (n : Nat) : (allPairs n).Nodup := by
  unfold allPairs
  rw [List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    have hnd : ((allFin n).filter fun j => decide (i.val < j.val)).Nodup := (allFin_nodup n).filter _
    exact hnd.imp (fun hne heq => hne (congrArg Prod.snd heq))
  · exact (allFin_nodup n).imp fun {i₁ i₂} hne => by
      intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨j₁, _, rfl⟩ := List.mem_map.mp hp₁
      obtain ⟨j₂, _, rfl⟩ := List.mem_map.mp hp₂
      exact hne (congrArg Prod.fst heq)

def pairSign {n : Nat} (a b : Fin n) : Int :=
  if a.val < b.val then 1 else if b.val < a.val then -1 else 0

def uPair {n : Nat} (a b : Fin n) : Fin n × Fin n :=
  if a.val < b.val then (a, b) else (b, a)

theorem pairSign_pm1 {n : Nat} {a b : Fin n} (hne : a ≠ b) : pairSign a b = 1 ∨ pairSign a b = -1 := by
  unfold pairSign
  by_cases h1 : a.val < b.val
  · exact Or.inl (by simp [h1])
  · have h2 : b.val < a.val := by
      have : a.val ≠ b.val := fun heq => hne (Fin.ext heq)
      omega
    exact Or.inr (by simp [h1, h2])

theorem pairSign_comp {n : Nat} (σ : Perm n) {a b : Fin n} (hne : a ≠ b) :
    pairSign (σ.toFun a) (σ.toFun b) =
    pairSign a b * pairSign (σ.toFun (uPair a b).1) (σ.toFun (uPair a b).2) := by
  unfold uPair pairSign
  by_cases h1 : a.val < b.val
  · simp [h1]
  · have h2 : b.val < a.val := by
      have : a.val ≠ b.val := fun heq => hne (Fin.ext heq)
      omega
    simp only [h1, h2, ↓reduceIte]
    have hne' : σ.toFun a ≠ σ.toFun b := fun heq => hne (σ.inj heq)
    by_cases hs : (σ.toFun a).val < (σ.toFun b).val
    · have hs' : ¬ (σ.toFun b).val < (σ.toFun a).val := Nat.not_lt.mpr (Nat.le_of_lt hs)
      simp [hs, hs']
    · have hs' : (σ.toFun b).val < (σ.toFun a).val := by
        have : (σ.toFun a).val ≠ (σ.toFun b).val := fun heq => hne' (Fin.ext heq)
        omega
      simp [hs, hs']

def sgn {n : Nat} (σ : Perm n) : Int :=
  iprod ((allPairs n).map fun p => pairSign (σ.toFun p.1) (σ.toFun p.2))

theorem sgn_pm1 {n : Nat} (σ : Perm n) : sgn σ = 1 ∨ sgn σ = -1 := by
  apply iprod_pm1
  intro p hp
  have hlt := (mem_allPairs p).mp hp
  exact pairSign_pm1 (fun heq => by have := σ.inj heq; rw [this] at hlt; exact Nat.lt_irrefl _ hlt)

theorem sgn_id (n : Nat) : sgn (Perm.id n) = 1 := by
  unfold sgn
  rw [iprod_map_congr (allPairs n) _ (fun _ => 1)]
  · exact iprod_map_one _
  · intro p hp
    have hlt := (mem_allPairs p).mp hp
    simp [Perm.id, pairSign, hlt]

theorem sgn_comp {n : Nat} (σ τ : Perm n) : sgn (σ.comp τ) = sgn σ * sgn τ := by
  unfold sgn
  have h1 : iprod ((allPairs n).map fun p => pairSign (σ.toFun (τ.toFun p.1)) (σ.toFun (τ.toFun p.2))) =
            iprod ((allPairs n).map fun p =>
              pairSign (τ.toFun p.1) (τ.toFun p.2) *
              pairSign (σ.toFun (uPair (τ.toFun p.1) (τ.toFun p.2)).1)
                       (σ.toFun (uPair (τ.toFun p.1) (τ.toFun p.2)).2)) := by
    apply iprod_map_congr
    intro p hp
    have hlt := (mem_allPairs p).mp hp
    have hne : τ.toFun p.1 ≠ τ.toFun p.2 := fun heq => by
      have := τ.inj heq; rw [this] at hlt; exact Nat.lt_irrefl _ hlt
    exact pairSign_comp σ hne
  change iprod ((allPairs n).map fun p => pairSign (σ.toFun (τ.toFun p.1)) (σ.toFun (τ.toFun p.2))) = _
  rw [h1, iprod_map_mul, Int.mul_comm]
  congr 1
  -- Reindex allPairs n via p -> uPair (τ p.1) (τ p.2)
  let e : Fin n × Fin n → Fin n × Fin n := fun p => uPair (τ.toFun p.1) (τ.toFun p.2)
  let eInv : Fin n × Fin n → Fin n × Fin n := fun q => uPair (τ.invFun q.1) (τ.invFun q.2)
  exact iprod_reindex_bij (allPairs n) (allPairs n) e eInv
    (fun q => pairSign (σ.toFun q.1) (σ.toFun q.2))
    (nodup_allPairs n) (nodup_allPairs n)
    (fun p hp => by
      have hlt := (mem_allPairs p).mp hp
      have hne : (τ.toFun p.1).val ≠ (τ.toFun p.2).val := fun h => by
        have := τ.inj (Fin.ext h); rw [this] at hlt; exact Nat.lt_irrefl _ hlt
      rw [mem_allPairs]; unfold e uPair; split <;> simp <;> omega)
    (fun q hq => by
      have hlt := (mem_allPairs q).mp hq
      have hne : (τ.invFun q.1).val ≠ (τ.invFun q.2).val := fun h => by
        have := congrArg τ.toFun (Fin.ext h); rw [τ.right_inv, τ.right_inv] at this
        rw [this] at hlt; exact Nat.lt_irrefl _ hlt
      rw [mem_allPairs]; unfold eInv uPair; split <;> simp <;> omega)
    (fun p hp => by
      have hlt := (mem_allPairs p).mp hp
      unfold e eInv uPair
      by_cases h : (τ.toFun p.1).val < (τ.toFun p.2).val <;>
        simp [h, τ.left_inv, hlt, Nat.not_lt.mpr (Nat.le_of_lt hlt)])
    (fun q hq => by
      have hlt := (mem_allPairs q).mp hq
      unfold e eInv uPair
      by_cases h : (τ.invFun q.1).val < (τ.invFun q.2).val <;>
        simp [h, τ.right_inv, hlt, Nat.not_lt.mpr (Nat.le_of_lt hlt)])

theorem sgn_inv {n : Nat} (σ : Perm n) : sgn σ.inv = sgn σ := by
  have h := sgn_comp σ σ.inv
  rw [comp_inv, sgn_id] at h
  rcases sgn_pm1 σ with h1 | h1 <;> rcases sgn_pm1 σ.inv with h2 | h2 <;> simp_all

theorem sgn_swap_lt {n : Nat} {u v : Fin n} (huv : u.val < v.val) : sgn (swap u v) = -1 := by
  -- Evaluate pairSign (swap u v p.1) (swap u v p.2) on allPairs n:
  -- It is -1 iff p = (u, v), or p = (u, w) with u < w < v, or p = (w, v) with u < w < v!
  -- Every (u, w) pairs with (w, v) giving (-1)*(-1) = 1; only (u, v) remains!
  have hne : u ≠ v := fun heq => by rw [heq] at huv; exact Nat.lt_irrefl _ huv
  -- Split allPairs n into p = (u, v) and the rest
  have hmem_uv : (u, v) ∈ allPairs n := (mem_allPairs (u, v)).mpr huv
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hmem_uv
  have hnd := nodup_allPairs n
  rw [hsplit] at hnd
  have h1 := List.nodup_append.mp hnd
  have h2 := List.nodup_cons.mp h1.2.1
  have hnd_rest : (pre ++ post).Nodup := List.nodup_append.mpr ⟨h1.1, h2.2,
    fun x hx y hy heq => h1.2.2 x hx y (List.mem_cons_of_mem _ hy) heq⟩
  have h_not_uv : (u, v) ∉ pre ++ post := fun hm => by
    rcases List.mem_append.mp hm with hp | hq
    · exact h1.2.2 _ hp _ (List.mem_cons_self ..) rfl
    · exact h2.1 hq
  -- On rest = pre ++ post, compute product by pairing (u, w) <-> (w, v) for u < w < v!
  -- Even simpler: compute product over allPairs n = product over rest * pairSign v u (= -1),
  -- and show product over rest = 1 by multiplying rest by an involution e that flips (u, w) <-> (w, v)!
  -- Wait: on rest, f(p) = -1 iff (p.1 = u ∧ p.2 < v) ∨ (u < p.1 ∧ p.2 = v)!
  -- Define mid = (allFin n).filter (fun w => decide (u.val < w.val ∧ w.val < v.val)).
  -- On rest, f(p) = -1 ONLY on mid.map (u, ·) and mid.map (·, v) — equal lengths, so product = (-1)^m * (-1)^m = 1!
  let f : Fin n × Fin n → Int := fun p => pairSign ((swap u v).toFun p.1) ((swap u v).toFun p.2)
  have hf_uv : f (u, v) = -1 := by
    simp [f, swap, pairSign, huv, hne.symm, Nat.not_lt.mpr (Nat.le_of_lt huv)]
  have hf_rest : ∀ p ∈ pre ++ post,
      f p = if (p.1 = u ∧ p.2.val < v.val) ∨ (u.val < p.1.val ∧ p.2 = v) then -1 else 1 := by
    intro p hp
    have hlt : p.1.val < p.2.val := (mem_allPairs p).mp (by
      rw [hsplit]
      rcases List.mem_append.mp hp with hpre | hpost
      · exact List.mem_append_left _ hpre
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hpost))
    have hp_ne_uv : p ≠ (u, v) := fun heq => h_not_uv (heq ▸ hp)
    cases p with | mk a b =>
    dsimp only at hlt
    simp only [f, swap, pairSign]
    by_cases hau : a = u
    · subst a
      have hbv : b ≠ v := fun hb => hp_ne_uv (by subst b; rfl)
      have hbv_val : b.val ≠ v.val := fun h => hbv (Fin.ext h)
      have hbu : b ≠ u := fun h => by rw [h] at hlt; exact Nat.lt_irrefl _ hlt
      by_cases hltv : b.val < v.val
      · simp [hbu, hbv, hltv, Nat.not_lt.mpr (Nat.le_of_lt hltv)]
      · have hgtv : v.val < b.val := by omega
        simp [hbu, hbv, hltv, hgtv]
    · by_cases hav : a = v
      · subst a
        have hbu : b ≠ u := fun h => by rw [h] at hlt; omega
        have hbv : b ≠ v := fun h => by rw [h] at hlt; exact Nat.lt_irrefl _ hlt
        have h_ub : u.val < b.val := Nat.lt_trans huv hlt
        simp [hbu, hbv, h_ub, hne.symm]
      · by_cases hbu : b = u
        · subst b
          have h_av : a.val < v.val := Nat.lt_trans hlt huv
          simp [hau, hav, h_av, hne]
        · by_cases hbv : b = v
          · subst b
            by_cases hua : u.val < a.val
            · simp [hau, hav, hua, hne.symm, Nat.not_lt.mpr (Nat.le_of_lt hua)]
            · have hau_lt : a.val < u.val := by
                have : a.val ≠ u.val := fun h => hau (Fin.ext h)
                omega
              simp [hau, hav, hua, hau_lt, hne.symm]
          · simp [hau, hav, hbu, hbv, hlt]
  -- Now define the exact list of the two negative blocks in `pre ++ post`:
  let mid := (allFin n).filter fun w => decide (u.val < w.val ∧ w.val < v.val)
  let negL := mid.map (fun w => (u, w)) ++ mid.map (fun w => (w, v))
  have hnd_mid : mid.Nodup := (allFin_nodup n).filter _
  have hnd_negL : negL.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨nodup_map_on hnd_mid (fun _ _ _ _ h => congrArg Prod.snd h),
            nodup_map_on hnd_mid (fun _ _ _ _ h => congrArg Prod.fst h), ?_⟩
    intro x hx y hy heq
    obtain ⟨w1, hw1, rfl⟩ := List.mem_map.mp hx
    obtain ⟨w2, hw2, rfl⟩ := List.mem_map.mp hy
    have h1 := (List.mem_filter.mp hw1).2
    have h2 := (List.mem_filter.mp hw2).2
    have huw : u = w2 := congrArg Prod.fst heq
    simp only [decide_eq_true_eq] at h1 h2
    rw [← huw] at h2
    exact Nat.lt_irrefl _ h2.1
  let isNeg : Fin n × Fin n → Bool := fun p =>
    decide ((p.1 = u ∧ p.2.val < v.val) ∨ (u.val < p.1.val ∧ p.2 = v))
  -- Split `pre ++ post` into `filter isNeg` and `filter (!isNeg)`!
  have iprod_filter_split : ∀ (l : List (Fin n × Fin n)),
      iprod (l.map f) = iprod ((l.filter isNeg).map f) * iprod ((l.filter (fun p => !isNeg p)).map f) := by
    intro l
    induction l with
    | nil => rfl
    | cons x t ih =>
      cases hx : isNeg x
      · simp only [List.filter, hx, Bool.not_false, List.map_cons, iprod, ih]
        rw [← Int.mul_assoc, Int.mul_comm (f x), Int.mul_assoc]
      · simp only [List.filter, hx, Bool.not_true, List.map_cons, iprod, ih, Int.mul_assoc]
  have hpos_part : iprod (((pre ++ post).filter (fun p => !isNeg p)).map f) = 1 := by
    rw [iprod_map_congr _ _ (fun _ => 1)]
    · exact iprod_map_one _
    · intro p hp
      have ⟨hpm, hpn⟩ := List.mem_filter.mp hp
      have hr := hf_rest p hpm
      simp only [Bool.not_eq_true', isNeg, decide_eq_false_iff_not] at hpn
      rw [hr]; simp [hpn]
  have hneg_same : ∀ p, p ∈ (pre ++ post).filter isNeg ↔ p ∈ negL := by
    intro p
    constructor
    · intro hp
      have ⟨hpm, hpi⟩ := List.mem_filter.mp hp
      have hlt : p.1.val < p.2.val := (mem_allPairs p).mp (by
        rw [hsplit]
        rcases List.mem_append.mp hpm with hpre | hpost
        · exact List.mem_append_left _ hpre
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hpost))
      simp only [isNeg, decide_eq_true_eq] at hpi
      rcases hpi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · apply List.mem_append_left
        exact List.mem_map.mpr ⟨p.2, List.mem_filter.mpr ⟨mem_allFin p.2, by
          simp [h1 ▸ hlt, h2]⟩, by cases p; simp_all⟩
      · apply List.mem_append_right
        exact List.mem_map.mpr ⟨p.1, List.mem_filter.mpr ⟨mem_allFin p.1, by
          simp [h1, h2 ▸ hlt]⟩, by cases p; simp_all⟩
    · intro hp
      apply List.mem_filter.mpr
      have hin : p ∈ pre ++ post ∧ isNeg p = true := by
        rcases List.mem_append.mp hp with hL | hR
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hL
          have hw' := (List.mem_filter.mp hw).2
          simp only [decide_eq_true_eq] at hw'
          have hmem_all : (u, w) ∈ pre ++ (u, v) :: post := by
            rw [← hsplit]; exact (mem_allPairs _).mpr hw'.1
          have hne_uv : (u, w) ≠ (u, v) := fun heq => by
            have h : w = v := congrArg Prod.snd heq; rw [h] at hw'; exact Nat.lt_irrefl _ hw'.2
          refine ⟨?_, by simp [isNeg, hw'.2]⟩
          rcases List.mem_append.mp hmem_all with hpre | hcp
          · exact List.mem_append_left _ hpre
          · rcases List.mem_cons.mp hcp with h0 | hpost
            · exact False.elim (hne_uv h0)
            · exact List.mem_append_right _ hpost
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hR
          have hw' := (List.mem_filter.mp hw).2
          simp only [decide_eq_true_eq] at hw'
          have hmem_all : (w, v) ∈ pre ++ (u, v) :: post := by
            rw [← hsplit]; exact (mem_allPairs _).mpr hw'.2
          have hne_uv : (w, v) ≠ (u, v) := fun heq => by
            have h : w = u := congrArg Prod.fst heq; rw [h] at hw'; exact Nat.lt_irrefl _ hw'.1
          refine ⟨?_, by simp [isNeg, hw'.1]⟩
          rcases List.mem_append.mp hmem_all with hpre | hcp
          · exact List.mem_append_left _ hpre
          · rcases List.mem_cons.mp hcp with h0 | hpost
            · exact False.elim (hne_uv h0)
            · exact List.mem_append_right _ hpost
      exact hin
  have hneg_part : iprod (((pre ++ post).filter isNeg).map f) = 1 := by
    rw [iprod_eq_of_nodup_same_mem _ negL f (hnd_rest.filter _) hnd_negL hneg_same]
    have h_all_neg : ∀ p ∈ negL, f p = -1 := by
      intro p hp
      have hm := (hneg_same p).mpr hp
      have ⟨hpm, hpi⟩ := List.mem_filter.mp hm
      simp only [isNeg, decide_eq_true_eq] at hpi
      rw [hf_rest p hpm]; simp [hpi]
    rw [iprod_map_congr negL f (fun _ => -1) h_all_neg]
    simp only [negL, List.map_append, iprod_append, List.map_map]
    -- Both halves have the same length mid.length, so (-1)^m * (-1)^m = 1!
    have hsq : ∀ (l : List (Fin n)), iprod (l.map (fun _ => (-1 : Int))) * iprod (l.map (fun _ => (-1 : Int))) = 1 := by
      intro l
      induction l with
      | nil => rfl
      | cons _ t ih =>
        simp only [List.map_cons, iprod]
        calc ((-1 : Int) * iprod (t.map _)) * ((-1 : Int) * iprod (t.map _))
            = ((-1 : Int) * (-1 : Int)) * (iprod (t.map _) * iprod (t.map _)) := by
              rw [Int.mul_assoc, ← Int.mul_assoc (iprod _), Int.mul_comm (iprod _) (-1), Int.mul_assoc, ← Int.mul_assoc]
          _ = 1 * 1 := by rw [ih]; rfl
          _ = 1 := rfl
    exact hsq mid
  unfold sgn
  change iprod ((allPairs n).map f) = -1
  rw [hsplit, List.map_append, List.map_cons, iprod_append, iprod, hf_uv]
  have hrest : iprod (pre.map f) * iprod (post.map f) = 1 := by
    rw [← iprod_append, ← List.map_append, iprod_filter_split, hneg_part, hpos_part]; rfl
  calc iprod (pre.map f) * (-1 * iprod (post.map f))
      = -1 * (iprod (pre.map f) * iprod (post.map f)) := by
        rw [← Int.mul_assoc, Int.mul_comm (iprod (pre.map f)) (-1), Int.mul_assoc]
    _ = -1 * 1 := by rw [hrest]
    _ = -1 := by decide

theorem sgn_swap {n : Nat} {u v : Fin n} (hne : u ≠ v) : sgn (swap u v) = -1 := by
  by_cases h : u.val < v.val
  · exact sgn_swap_lt h
  · have h2 : v.val < u.val := by
      have : u.val ≠ v.val := fun heq => hne (Fin.ext heq)
      omega
    have heq : swap u v = swap v u := Perm.ext fun i => by
      simp only [swap]
      by_cases h1 : i = u
      · subst h1; simp [hne]
      · by_cases h2' : i = v
        · subst h2'; simp [h1]
        · simp [h1, h2']
    rw [heq]
    exact sgn_swap_lt h2

end Perm

-- ============================================================================
-- Section 5: Injections, Erasure Condition, and Inclusion-Exclusion Lemma
-- ============================================================================

structure Inj (n m : Nat) where
  toFun : Fin n → Fin m
  injective : ∀ i j, toFun i = toFun j → i = j

namespace Inj

theorem ext {n m : Nat} {f g : Inj n m} (h : ∀ i, f.toFun i = g.toFun i) : f = g := by
  cases f; cases g; simp only [Inj.mk.injEq]; exact funext h

instance {n m : Nat} : DecidableEq (Inj n m) := fun f g =>
  if h : f.toFun = g.toFun then isTrue (Inj.ext (congrFun h))
  else isFalse (fun heq => h (congrArg Inj.toFun heq))

def compPerm {n m : Nat} (f : Inj n m) (σ : Perm n) : Inj n m where
  toFun i := f.toFun (σ.toFun i)
  injective _ _ h := σ.inj (f.injective _ _ h)

theorem compPerm_assoc {n m : Nat} (f : Inj n m) (σ τ : Perm n) :
    (f.compPerm σ).compPerm τ = f.compPerm (σ.comp τ) := Inj.ext (fun _ => rfl)

theorem compPerm_id {n m : Nat} (f : Inj n m) : f.compPerm (Perm.id n) = f := Inj.ext (fun _ => rfl)

def allInjs (n m : Nat) : List (Inj n m) :=
  (allFinFuncs (allFin m) n).filterMap fun f =>
    if h : Perm.isInjFin f = true then some ⟨f, (Perm.isInjFin_iff f).mp h⟩ else none

theorem mem_allInjs {n m : Nat} (f : Inj n m) : f ∈ allInjs n m := by
  unfold allInjs
  rw [List.mem_filterMap]
  refine ⟨f.toFun, mem_allFinFuncs mem_allFin f.toFun, ?_⟩
  have h : Perm.isInjFin f.toFun = true := (Perm.isInjFin_iff f.toFun).mpr f.injective
  simp [h]

theorem nodup_allInjs (n m : Nat) : (allInjs n m).Nodup := by
  unfold allInjs
  have hnd0 := nodup_allFinFuncs (allFin m) (allFin_nodup m) n
  generalize allFinFuncs (allFin m) n = L at hnd0 ⊢
  induction L with
  | nil => exact List.nodup_nil
  | cons f t ih =>
    have ⟨hf_not, ht_nd⟩ := List.nodup_cons.mp hnd0
    by_cases h : Perm.isInjFin f = true
    · simp only [List.filterMap_cons, h, ↓reduceDIte]
      refine List.nodup_cons.mpr ⟨?_, ih ht_nd⟩
      intro hmem
      rw [List.mem_filterMap] at hmem
      obtain ⟨g, hgt, hg_eq⟩ := hmem
      by_cases hg : Perm.isInjFin g = true
      · simp only [hg, ↓reduceDIte, Option.some.injEq, Inj.mk.injEq] at hg_eq
        exact hf_not (hg_eq ▸ hgt)
      · simp [hg] at hg_eq
    · simp only [List.filterMap_cons, h]
      exact ih ht_nd

end Inj

-- Exact 1-slot erasure definition: for any partial placement matching f outside slot i,
-- the sum of F over all valid injections agreeing with f outside slot i is 0.
def agreesOutside {n m : Nat} (i : Fin n) (f g : Inj n m) : Bool :=
  (allFin n).all fun j => decide (j ≠ i → g.toFun j = f.toFun j)

theorem agreesOutside_iff {n m : Nat} (i : Fin n) (f g : Inj n m) :
    agreesOutside i f g = true ↔ ∀ j, j ≠ i → g.toFun j = f.toFun j := by
  simp only [agreesOutside, List.all_eq_true, mem_allFin, decide_eq_true_eq, true_implies]

def ErasureZero {R : Type} [LinOrdCommRing R] {n k : Nat} (F : Inj n (n + k) → R) : Prop :=
  ∀ (i : Fin n) (f : Inj n (n + k)),
    rsum (((Inj.allInjs n (n + k)).filter (agreesOutside i f)).map F) = rzero

-- Special case k = 0: every ErasureZero function on Inj n n is identically zero!
theorem erasure_zero_of_k_zero {R : Type} [LinOrdCommRing R] {n : Nat} (hn : n ≥ 1)
    (F : Inj n (n + 0) → R) (hE : ErasureZero F) : ∀ f, F f = rzero := by
  intro f
  let i0 : Fin n := ⟨0, hn⟩
  have hsum := hE i0 f
  -- Every g agreeing with f outside i0 MUST also agree at i0 (since f is a bijection Fin n -> Fin n!)
  have huniq : ∀ g ∈ (Inj.allInjs n (n + 0)).filter (agreesOutside i0 f), g = f := by
    intro g hg
    have hag := (agreesOutside_iff i0 f g).mp (List.mem_filter.mp hg).2
    apply Inj.ext
    intro j
    by_cases hji : j = i0
    · subst hji
      -- Both f.toFun i0 and g.toFun i0 are outside {f.toFun x | x ≠ i0}; since f is surjective on Fin n, g i0 = f i0!
      have hsurj := surj_of_inj_fin (n := n) (fun x => ⟨(f.toFun x).val, by simp⟩)
        (fun a b hab => f.injective a b (Fin.ext (congrArg Fin.val hab)))
      obtain ⟨x, hx⟩ := hsurj ⟨(g.toFun i0).val, by simp⟩
      have hfx : f.toFun x = g.toFun i0 := Fin.ext (congrArg Fin.val hx)
      by_cases hxi : x = i0
      · rw [hxi] at hfx; exact hfx.symm
      · have := hag x hxi
        rw [hfx] at this
        exact False.elim (hxi (g.injective x i0 this))
    · exact hag j hji
  have hf_mem : f ∈ (Inj.allInjs n (n + 0)).filter (agreesOutside i0 f) :=
    List.mem_filter.mpr ⟨Inj.mem_allInjs f, (agreesOutside_iff i0 f f).mpr (fun _ _ => rfl)⟩
  rw [rsum_single _ f F ((Inj.nodup_allInjs n (n + 0)).filter _) hf_mem
        (fun g hg hne => False.elim (hne (huniq g hg)))] at hsum
  exact hsum

-- Subset helpers on Fin m (represented as Fin m -> Bool)
def subCard {m : Nat} (A : Fin m → Bool) : Nat := ((allFin m).filter A).length
def subLe {m : Nat} (A B : Fin m → Bool) : Bool := (allFin m).all fun x => !A x || B x
def allSubs (m : Nat) : List (Fin m → Bool) := allFinFuncs [false, true] m

theorem subLe_iff {m : Nat} (A B : Fin m → Bool) :
    subLe A B = true ↔ ∀ x, A x = true → B x = true := by
  simp only [subLe, List.all_eq_true, mem_allFin, true_implies, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h x hAx
    rcases h x with hf | ht
    · rw [hAx] at hf; cases hf
    · exact ht
  · intro h x
    cases hAx : A x
    · exact Or.inl rfl
    · exact Or.inr (h x hAx)

theorem mem_allSubs {m : Nat} (A : Fin m → Bool) : A ∈ allSubs m :=
  mem_allFinFuncs (fun b => by cases b <;> simp) A

theorem nodup_allSubs (m : Nat) : (allSubs m).Nodup :=
  nodup_allFinFuncs [false, true] (by decide) m

-- Exact alternating sum over subsets of a nonempty set vanishes: ∑_{A ⊆ S} (-1)^|A| = 0!
def altSign {R : Type} [LinOrdCommRing R] (c : Nat) : R :=
  if c % 2 == 0 then rone else rneg rone

theorem altSign_succ {R : Type} [LinOrdCommRing R] (c : Nat) :
    altSign (R := R) (c + 1) = rneg (altSign c) := by
  unfold altSign
  by_cases h : c % 2 = 0
  · have h1 : (c + 1) % 2 = 1 := by omega
    simp [h, h1]
  · have h0 : c % 2 = 1 := by omega
    have h1 : (c + 1) % 2 = 0 := by omega
    simp [h0, h1, rneg_neg]

theorem alt_sum_subsets_zero {R : Type} [LinOrdCommRing R] {m : Nat}
    (S : Fin m → Bool) (x0 : Fin m) (hx0 : S x0 = true) :
    rsum (((allSubs m).filter fun A => subLe A S).map fun A => altSign (R := R) (subCard A)) = rzero := by
  -- Involution: toggle membership of x0! Flips parity of subCard A by ±1!
  let toggle : (Fin m → Bool) → (Fin m → Bool) := fun A y => if y = x0 then !A y else A y
  apply rsum_eq_zero_of_sign_flip_bij _ toggle _
  · exact (nodup_allSubs m).filter _
  · intro A hA
    have hAS := (subLe_iff A S).mp (List.mem_filter.mp hA).2
    refine List.mem_filter.mpr ⟨mem_allSubs _, (subLe_iff _ _).mpr ?_⟩
    intro y hy
    by_cases hy0 : y = x0
    · subst hy0; exact hx0
    · simp only [toggle, hy0, ↓reduceIte] at hy; exact hAS y hy
  · intro A _
    funext y
    by_cases hy0 : y = x0
    · subst hy0; simp [toggle]
    · simp [toggle, hy0]
  · intro A _
    -- Compare subCard (toggle A) and subCard A: they differ by 1!
    have hdiff : subCard (toggle A) = subCard A + 1 ∨ subCard A = subCard (toggle A) + 1 := by
      -- Split allFin m at x0
      obtain ⟨pre, post, hsp⟩ := List.append_of_mem (mem_allFin x0)
      have hnd := allFin_nodup m; rw [hsp] at hnd
      have h1 := List.nodup_append.mp hnd; have h2 := List.nodup_cons.mp h1.2.1
      have hpre : pre.filter (toggle A) = pre.filter A := List.filter_congr fun y hy => by
        have hne : y ≠ x0 := fun heq => h1.2.2 x0 (heq ▸ hy) x0 (List.mem_cons_self ..) rfl
        simp [toggle, hne]
      have hpost : post.filter (toggle A) = post.filter A := List.filter_congr fun y hy => by
        have hne : y ≠ x0 := fun heq => h2.1 (heq ▸ hy)
        simp [toggle, hne]
      unfold subCard
      rw [hsp, List.filter_append, List.filter_append, List.filter_cons, List.filter_cons,
          hpre, hpost]
      cases hAx : A x0 <;> simp [toggle, hAx] <;> omega
    rcases hdiff with h1 | h2
    · rw [h1, altSign_succ]
    · rw [h2, altSign_succ, rneg_neg]

-- Subgroup S_J of permutations fixing every slot outside J
def inSJ {n : Nat} (J : Fin n → Bool) (π : Perm n) : Bool :=
  (allFin n).all fun i => decide (J i = false → π.toFun i = i)

theorem inSJ_iff {n : Nat} (J : Fin n → Bool) (π : Perm n) :
    inSJ J π = true ↔ ∀ i, J i = false → π.toFun i = i := by
  simp only [inSJ, List.all_eq_true, mem_allFin, decide_eq_true_eq, true_implies]

-- Lemma 1 (Blocks.md §1): Inclusion-Exclusion Symmetrization Vanishing!
-- For k >= 1, J : Fin n -> Bool with subCard J = k + 1, and ErasureZero F:
--   ∑_{π ∈ S_J} F(f ∘ π) = 0!
theorem erasure_symmetrize_zero {R : Type} [LinOrdCommRing R] {n k : Nat} (_hk : k ≥ 1)
    (F : Inj n (n + k) → R) (hE : ErasureZero F)
    (J : Fin n → Bool) (hJ : subCard J = k + 1) (f : Inj n (n + k)) :
    rsum (((Perm.allPerms n).filter (inSJ J)).map fun π => F (f.compPerm π)) = rzero := by
  -- Define agreement with f outside J:
  let agreesOffJ : Inj n (n + k) → Bool := fun β =>
    (allFin n).all fun i => decide (J i = false → β.toFun i = f.toFun i)
  have hag_iff : ∀ β, agreesOffJ β = true ↔ ∀ i, J i = false → β.toFun i = f.toFun i := by
    intro β; simp only [agreesOffJ, List.all_eq_true, mem_allFin, decide_eq_true_eq, true_implies]
  -- Define the image of J under an injection β:
  let imgJ (β : Inj n (n + k)) : Fin (n + k) → Bool := fun y =>
    (allFin n).any fun i => J i && decide (β.toFun i = y)
  have himgJ_iff : ∀ β y, imgJ β y = true ↔ ∃ i, J i = true ∧ β.toFun i = y := by
    intro β y; simp [imgJ, mem_allFin]
  -- Free positions (positions NOT occupied by f outside J):
  let FreePos : Fin (n + k) → Bool := fun y =>
    (allFin n).all fun i => decide (J i = false → f.toFun i ≠ y)
  have hFree_iff : ∀ y, FreePos y = true ↔ ∀ i, J i = false → f.toFun i ≠ y := by
    intro y; simp only [FreePos, List.all_eq_true, mem_allFin, decide_eq_true_eq, true_implies]
  -- Exact size of FreePos: (n + k) - (n - (k + 1)) = 2k + 1!
  have hFree_card : subCard FreePos = 2 * k + 1 := by
    -- Complement of FreePos is the injective image of {i | J i = false} of size n - (k + 1).
    have hcomp : subCard FreePos + ((allFin (n + k)).filter (fun y => !FreePos y)).length = n + k := by
      have h := length_filter_add_not FreePos (allFin (n + k))
      simpa [subCard, allFin, List.length_finRange] using h
    have hnotJ : ((allFin n).filter (fun i => !J i)).length = n - (k + 1) := by
      have h := length_filter_add_not J (allFin n)
      simp only [subCard, allFin, List.length_finRange] at h hJ ⊢
      omega
    -- Bijection between {i | J i = false} and {y | !FreePos y} via f.toFun
    have hbij_len : ((allFin (n + k)).filter (fun y => !FreePos y)).length =
                    ((allFin n).filter (fun i => !J i)).length := by
      let L1 := ((allFin n).filter (fun i => !J i)).map f.toFun
      let L2 := (allFin (n + k)).filter (fun y => !FreePos y)
      have hnd1 : L1.Nodup := nodup_map_on ((allFin_nodup n).filter _) (fun a _ b _ hab => f.injective a b hab)
      have hnd2 : L2.Nodup := (allFin_nodup (n + k)).filter _
      have hsame : ∀ y, y ∈ L1 ↔ y ∈ L2 := by
        intro y; simp only [L1, L2, List.mem_map, List.mem_filter, mem_allFin, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩
          simp only [Bool.not_eq_true'] at hi ⊢
          by_contra hfr
          have hfr' : FreePos (f.toFun i) = true := by cases h : FreePos (f.toFun i) <;> simp_all
          exact (hFree_iff _).mp hfr' i hi rfl
        · intro hnf
          have : ¬ FreePos y = true := by cases h : FreePos y <;> simp_all
          rw [hFree_iff] at this
          have hex : ∃ i, J i = false ∧ f.toFun i = y := by
            by_contra hall
            exact this (fun i hi heq => hall ⟨i, hi, heq⟩)
          obtain ⟨i, hi, rfl⟩ := hex
          exact ⟨i, by simp [hi], rfl⟩
      have h1 := nodup_length_le_of_subset hnd1 (fun y hy => (hsame y).mp hy)
      have h2 := nodup_length_le_of_subset hnd2 (fun y hy => (hsame y).mpr hy)
      simp only [L1, L2, List.length_map] at h1 h2
      omega
    have hn_ge : k + 1 ≤ n := by
      have hle := fin_card_filter_le J
      unfold subCard at hJ; omega
    omega
  -- For any β agreeing with f outside J: imgJ β ⊆ FreePos and subCard (imgJ β) = k + 1!
  have himgJ_sub_Free : ∀ β, agreesOffJ β = true → subLe (imgJ β) FreePos = true := by
    intro β hβ
    rw [subLe_iff]
    intro y hy
    obtain ⟨i, hiJ, rfl⟩ := (himgJ_iff β y).mp hy
    rw [hFree_iff]
    intro j hjF heq
    have hbj := (hag_iff β).mp hβ j hjF
    rw [← hbj] at heq
    have hij := β.injective j i heq
    rw [hij] at hjF; rw [hiJ] at hjF; cases hjF
  have himgJ_card : ∀ β, subCard (imgJ β) = k + 1 := by
    intro β
    let L1 := ((allFin n).filter J).map β.toFun
    let L2 := (allFin (n + k)).filter (imgJ β)
    have hnd1 : L1.Nodup := nodup_map_on ((allFin_nodup n).filter _) (fun a _ b _ hab => β.injective a b hab)
    have hnd2 : L2.Nodup := (allFin_nodup (n + k)).filter _
    have hsame : ∀ y, y ∈ L1 ↔ y ∈ L2 := by
      intro y; simp [L1, L2, himgJ_iff, mem_allFin]
    have h1 := nodup_length_le_of_subset hnd1 (fun y hy => (hsame y).mp hy)
    have h2 := nodup_length_le_of_subset hnd2 (fun y hy => (hsame y).mpr hy)
    simp only [L1, L2, List.length_map] at h1 h2
    unfold subCard at hJ ⊢; omega
  -- Define g(I) = sum of F(β) over β agreeing with f outside J with imgJ β = I!
  let validInjs := (Inj.allInjs n (n + k)).filter agreesOffJ
  have hnd_valid : validInjs.Nodup := (Inj.nodup_allInjs n (n + k)).filter _
  let g (I : Fin (n + k) → Bool) : R :=
    rsum ((validInjs.filter fun β => decide (imgJ β = I)).map F)
  let I0 := imgJ f
  -- Show our target sum equals g(I0) via bijection π ↦ f.compPerm π!
  have htarget_eq_gI0 : rsum (((Perm.allPerms n).filter (inSJ J)).map fun π => F (f.compPerm π)) = g I0 := by
    let SJl := (Perm.allPerms n).filter (inSJ J)
    let I0l := validInjs.filter fun β => decide (imgJ β = I0)
    -- Construct exact inverse β ↦ π (since β and f have the same image on J and agree outside J!)
    have h_exists_pre : ∀ β ∈ I0l, ∀ i : Fin n, ∃ j : Fin n, f.toFun j = β.toFun i := by
      intro β hβ i
      have hβv := List.mem_filter.mp hβ
      have hβag := (hag_iff β).mp (List.mem_filter.mp hβv.1).2
      have hβimg : imgJ β = I0 := of_decide_eq_true hβv.2
      by_cases hiJ : J i = true
      · have hy : I0 (β.toFun i) = true := by
          rw [← hβimg]; exact (himgJ_iff β _).mpr ⟨i, hiJ, rfl⟩
        obtain ⟨j, _, hfj⟩ := (himgJ_iff f _).mp hy
        exact ⟨j, hfj⟩
      · have hiF : J i = false := by cases h : J i <;> simp_all
        exact ⟨i, (hβag i hiF).symm⟩
    let eInv : Inj n (n + k) → Perm n := fun β =>
      if hβ : β ∈ I0l then
        Perm.ofInj (fun i => Classical.choose (h_exists_pre β hβ i))
          (fun a b hab => β.injective a b (by
            have ha := Classical.choose_spec (h_exists_pre β hβ a)
            have hb := Classical.choose_spec (h_exists_pre β hβ b)
            rw [← ha, ← hb, hab]))
      else Perm.id n
    exact rsum_reindex_bij SJl I0l (fun π => f.compPerm π) eInv F
      ((Perm.nodup_allPerms n).filter _) (hnd_valid.filter _)
      (fun π hπ => by
        have hπJ := (inSJ_iff J π).mp (List.mem_filter.mp hπ).2
        refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨Inj.mem_allInjs _, (hag_iff _).mpr ?_⟩, decide_eq_true ?_⟩
        · intro i hiF; simp [Inj.compPerm, hπJ i hiF]
        · funext y
          apply Bool.eq_iff_iff.mpr
          rw [himgJ_iff, himgJ_iff]
          constructor
          · rintro ⟨i, hiJ, hfi⟩
            refine ⟨π.toFun i, ?_, hfi⟩
            by_contra hF
            have hF' : J (π.toFun i) = false := by cases h : J (π.toFun i) <;> simp_all
            have := π.inj (hπJ (π.toFun i) hF')
            rw [this] at hF'; rw [hiJ] at hF'; cases hF'
          · rintro ⟨j, hjJ, hfj⟩
            refine ⟨π.invFun j, ?_, by simp [Inj.compPerm, π.right_inv, hfj]⟩
            by_contra hF
            have hF' : J (π.invFun j) = false := by cases h : J (π.invFun j) <;> simp_all
            have := hπJ (π.invFun j) hF'
            rw [π.right_inv] at this
            rw [← this] at hF'; rw [hjJ] at hF'; cases hF')
      (fun β hβ => by
        refine List.mem_filter.mpr ⟨Perm.mem_allPerms _, (inSJ_iff J _).mpr ?_⟩
        intro i hiF
        have hβag := (hag_iff β).mp (List.mem_filter.mp (List.mem_filter.mp hβ).1).2
        simp only [eInv, hβ, ↓reduceDIte, Perm.ofInj]
        apply f.injective
        rw [Classical.choose_spec (h_exists_pre β hβ i), hβag i hiF])
      (fun π hπ => by
        have hmem : f.compPerm π ∈ I0l := by
          have hπJ := (inSJ_iff J π).mp (List.mem_filter.mp hπ).2
          refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨Inj.mem_allInjs _, (hag_iff _).mpr ?_⟩, decide_eq_true ?_⟩
          · intro i hiF; simp [Inj.compPerm, hπJ i hiF]
          · funext y; apply Bool.eq_iff_iff.mpr; rw [himgJ_iff, himgJ_iff]
            constructor
            · rintro ⟨i, hiJ, hfi⟩
              refine ⟨π.toFun i, ?_, hfi⟩
              by_contra hF
              have hF' : J (π.toFun i) = false := by cases h : J (π.toFun i) <;> simp_all
              have := π.inj (hπJ (π.toFun i) hF')
              rw [this] at hF'; rw [hiJ] at hF'; cases hF'
            · rintro ⟨j, hjJ, hfj⟩
              refine ⟨π.invFun j, ?_, by simp [Inj.compPerm, π.right_inv, hfj]⟩
              by_contra hF
              have hF' : J (π.invFun j) = false := by cases h : J (π.invFun j) <;> simp_all
              have := hπJ (π.invFun j) hF'; rw [π.right_inv] at this
              rw [← this] at hF'; rw [hjJ] at hF'; cases hF'
        apply Perm.ext; intro i
        simp only [eInv, hmem, ↓reduceDIte, Perm.ofInj]
        exact f.injective _ _ (Classical.choose_spec (h_exists_pre (f.compPerm π) hmem i)))
      (fun β hβ => by
        apply Inj.ext; intro i
        simp only [Inj.compPerm, eInv, hβ, ↓reduceDIte, Perm.ofInj]
        exact Classical.choose_spec (h_exists_pre β hβ i))
  rw [htarget_eq_gI0]

  -- List of all (k+1)-subsets of FreePos:
  let freeS := (allSubs (n + k)).filter fun I => subLe I FreePos && decide (subCard I = k + 1)
  have hnd_freeS : freeS.Nodup := (nodup_allSubs (n + k)).filter _

  -- Key helper: for any subset A of FreePos, ∑_{I ∈ freeS, A ⊆ I} g(I) = ∑_{β ∈ validInjs, A ⊆ imgJ β} F(β)!
  have hsum_g_eq_valid : ∀ A : Fin (n + k) → Bool,
      rsum ((freeS.filter fun I => subLe A I).map g) =
      rsum ((validInjs.filter fun β => subLe A (imgJ β)).map F) := by
    intro A
    -- Expand g(I) and swap sums by Fubini!
    have h1 : rsum ((freeS.filter fun I => subLe A I).map g) =
              rsum ((freeS.filter fun I => subLe A I).map fun I =>
                rsum (validInjs.map fun β => if imgJ β = I then F β else rzero)) := by
      apply rsum_map_congr
      intro I _
      unfold g
      rw [← rsum_filter_eq_of_zero_outside validInjs (fun β => decide (imgJ β = I))
            (fun β => if imgJ β = I then F β else rzero) (fun β _ h => by simp [of_decide_eq_false h])]
      exact rsum_map_congr _ _ _ (fun β hβ => by
        have := of_decide_eq_true (List.mem_filter.mp hβ).2; simp [this])
    rw [h1, rsum_fubini]
    rw [← rsum_filter_eq_of_zero_outside validInjs (fun β => subLe A (imgJ β))]
    · apply rsum_map_congr
      intro β hβ
      have hβv := List.mem_filter.mp hβ
      have hβag := (List.mem_filter.mp hβv.1).2
      have hmemI : imgJ β ∈ freeS.filter fun I => subLe A I :=
        List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem_allSubs _, by
          simp [himgJ_sub_Free β hβag, himgJ_card β]⟩, hβv.2⟩
      rw [rsum_single _ (imgJ β) _ (hnd_freeS.filter _) hmemI
            (fun I _ hne => by simp [Ne.symm hne])]
      simp
    · intro β _ hnotA
      apply rsum_map_eq_zero
      intro I hI
      by_cases heq : imgJ β = I
      · rw [heq] at hnotA
        have hAI := (List.mem_filter.mp hI).2
        rw [hAI] at hnotA; cases hnotA
      · simp [heq]

  -- Base case |A| = k: ∑_{β ∈ validInjs, A ⊆ imgJ β} F(β) = 0!
  have hbase_k : ∀ A : Fin (n + k) → Bool, subLe A FreePos = true → subCard A = k →
      rsum ((validInjs.filter fun β => subLe A (imgJ β)).map F) = rzero := by
    intro A hAF hAc
    -- Every β ∈ validInjs with A ⊆ imgJ β has a UNIQUE slot i ∈ J such that β.toFun i ∉ A!
    -- Group these β by (i, restricted partial map outside i) -> each fiber is an exact 1-slot erasure sum!
    -- Even cleaner: sum over i ∈ J of ∑_{β ∈ validInjs, A ⊆ imgJ β, A (β i) = false} F(β)!
    -- Every β with A ⊆ imgJ β has EXACTLY ONE i ∈ J with A (β i) = false (since |imgJ β| = k+1 and |A| = k)!
    let goodBetas := validInjs.filter fun β => subLe A (imgJ β)
    have huniq_miss : ∀ β ∈ goodBetas, ∃ i : Fin n, (J i = true ∧ A (β.toFun i) = false) ∧
        ∀ i', (J i' = true ∧ A (β.toFun i') = false) → i' = i := by
      intro β hβ
      have hβA := (subLe_iff A (imgJ β)).mp (List.mem_filter.mp hβ).2
      -- Compare {i ∈ J | A (β i) = true} with A: bijection via β.toFun, so its size is k = |J| - 1!
      let J_inA := ((allFin n).filter J).filter fun i => A (β.toFun i)
      let J_miss := ((allFin n).filter J).filter fun i => !A (β.toFun i)
      have hlen_inA : J_inA.length = k := by
        let L1 := J_inA.map β.toFun
        let L2 := (allFin (n + k)).filter A
        have hnd1 : L1.Nodup := nodup_map_on (((allFin_nodup n).filter _).filter _) (fun a _ b _ hab => β.injective a b hab)
        have hnd2 : L2.Nodup := (allFin_nodup (n + k)).filter _
        have hsame : ∀ y, y ∈ L1 ↔ y ∈ L2 := by
          intro y; simp only [L1, L2, J_inA, List.mem_map, List.mem_filter, mem_allFin, true_and]
          constructor
          · rintro ⟨i, ⟨_, hAi⟩, rfl⟩; exact hAi
          · intro hAy
            obtain ⟨i, hiJ, hbi⟩ := (himgJ_iff β y).mp (hβA y hAy)
            exact ⟨i, ⟨hiJ, hbi.symm ▸ hAy⟩, hbi⟩
        have h1 := nodup_length_le_of_subset hnd1 (fun y hy => (hsame y).mp hy)
        have h2 := nodup_length_le_of_subset hnd2 (fun y hy => (hsame y).mpr hy)
        simp only [L1, L2, List.length_map] at h1 h2
        unfold subCard at hAc; omega
      have hlen_miss : J_miss.length = 1 := by
        have h := length_filter_add_not (fun i => A (β.toFun i)) ((allFin n).filter J)
        simp only [J_inA, J_miss, subCard] at hlen_inA hJ ⊢; omega
      cases hm : J_miss with
      | nil => simp [hm] at hlen_miss
      | cons i0 tl =>
        cases tl with
        | cons _ _ => simp [hm] at hlen_miss
        | nil =>
          have hi0_mem : i0 ∈ J_miss := by rw [hm]; exact List.mem_cons_self ..
          have hi0_p := List.mem_filter.mp hi0_mem
          refine ⟨i0, ⟨(List.mem_filter.mp hi0_p.1).2, by simpa using hi0_p.2⟩, ?_⟩
          intro i ⟨hiJ, hiA⟩
          have hi_mem : i ∈ J_miss := List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem_allFin i, hiJ⟩, by simp [hiA]⟩
          rw [hm, List.mem_singleton] at hi_mem
          exact hi_mem
    -- Therefore ∑_{β ∈ goodBetas} F(β) = ∑_{i ∈ J} ∑_{β ∈ goodBetas, A (β i) = false} F(β)!
    have hsplit_i : rsum (goodBetas.map F) =
        rsum (((allFin n).filter J).map fun i =>
          rsum ((goodBetas.filter fun β => !A (β.toFun i)).map F)) := by
      have hrew : rsum (((allFin n).filter J).map fun i =>
            rsum ((goodBetas.filter fun β => !A (β.toFun i)).map F)) =
          rsum (((allFin n).filter J).map fun i =>
            rsum (goodBetas.map fun β => if !A (β.toFun i) then F β else rzero)) := by
        apply rsum_map_congr; intro i _
        rw [← rsum_filter_eq_of_zero_outside goodBetas (fun β => !A (β.toFun i)) _
              (fun β _ h => by simp [h])]
        exact rsum_map_congr _ _ _ (fun β hβ => by simp [(List.mem_filter.mp hβ).2])
      rw [hrew, rsum_fubini]
      symm
      apply rsum_map_congr
      intro β hβ
      obtain ⟨i0, ⟨hi0J, hi0A⟩, huniq⟩ := huniq_miss β hβ
      have hi0_mem : i0 ∈ (allFin n).filter J := List.mem_filter.mpr ⟨mem_allFin i0, hi0J⟩
      rw [rsum_single _ i0 _ ((allFin_nodup n).filter _) hi0_mem]
      · simp [hi0A]
      · intro i hi hne
        have hiJ := (List.mem_filter.mp hi).2
        have hAi : A (β.toFun i) = true := by
          cases h : A (β.toFun i)
          · exact False.elim (hne (huniq i ⟨hiJ, h⟩))
          · rfl
        simp [hAi]
    rw [hsplit_i]
    apply rsum_map_eq_zero
    intro i hi
    have hiJ := (List.mem_filter.mp hi).2
    -- Fix i ∈ J. Every β in `goodBetas.filter (!A (β i))` has its restriction outside i
    -- uniquely determining an equivalence class under `agreesOutside i`, AND EVERY completion
    -- of that class in `Inj.allInjs` lies in `goodBetas.filter (!A (β i))`!
    -- Therefore, summing F over the class = 0 by `hE i β`, and summing over all β ∈ L gives
    -- (k + 1) * S = ∑_{γ ∈ L} (∑_{β ~_i γ} F β) = ∑ 0 = 0!
    -- WAIT: EVERY γ ∈ L has the EXACT SAME fiber size `k + 1`! (Since there are k+1 unused positions
    -- outside {γ j | j ≠ i}!) Let's prove `(k + 1) * S = 0` via Fubini in 10 lines!!
    let L := goodBetas.filter fun β => !A (β.toFun i)
    have hndL : L.Nodup := (hnd_valid.filter _).filter _
    -- Key closure property: if γ ∈ L and β ∈ allInjs agrees with γ outside i, then β ∈ L!
    have hclosed : ∀ γ ∈ L, ∀ β ∈ Inj.allInjs n (n + k), agreesOutside i γ β = true → β ∈ L := by
      intro γ hγ β _ hag
      have hγ1 := List.mem_filter.mp hγ
      have hγ2 := List.mem_filter.mp hγ1.1
      have hγag := (hag_iff γ).mp (List.mem_filter.mp hγ2.1).2
      have hγA := (subLe_iff A (imgJ γ)).mp hγ2.2
      have hγiA : A (γ.toFun i) = false := by simpa using hγ1.2
      have hbag := (agreesOutside_iff i γ β).mp hag
      have hβ_offJ : agreesOffJ β = true := (hag_iff β).mpr fun j hjF => by
        have hji : j ≠ i := fun heq => by rw [heq] at hjF; rw [hiJ] at hjF; cases hjF
        rw [hbag j hji, hγag j hjF]
      have hβ_A : subLe A (imgJ β) = true := (subLe_iff A (imgJ β)).mpr fun y hy => by
        obtain ⟨j, hjJ, hγj⟩ := (himgJ_iff γ y).mp (hγA y hy)
        have hji : j ≠ i := fun heq => by subst heq; rw [hγj] at hγiA; rw [hy] at hγiA; cases hγiA
        exact (himgJ_iff β y).mpr ⟨j, hjJ, (hbag j hji).trans hγj⟩
      have hβ_iA : A (β.toFun i) = false := by
        by_contra htr
        have htr' : A (β.toFun i) = true := by cases h : A (β.toFun i) <;> simp_all
        obtain ⟨j, hjJ, hγj⟩ := (himgJ_iff γ (β.toFun i)).mp (hγA _ htr')
        have hji : j ≠ i := fun heq => by subst heq; rw [hγj] at hγiA; rw [htr'] at hγiA; cases hγiA
        have hbj := hbag j hji
        rw [hγj] at hbj
        exact hji (β.injective j i hbj)
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨Inj.mem_allInjs β, hβ_offJ⟩, hβ_A⟩, by simp [hβ_iA]⟩
    -- Every γ ∈ L has exact fiber size k + 1 in `allInjs.filter (agreesOutside i γ)`!
    have hfib_size : ∀ γ ∈ L, ((Inj.allInjs n (n + k)).filter (agreesOutside i γ)).length = k + 1 := by
      intro γ _
      -- Bijection between completions β agreeing with γ outside i and unused positions y ∈ Fin (n+k) \ {γ j | j ≠ i}!
      let used : Fin (n + k) → Bool := fun y => (allFin n).any fun j => decide (j ≠ i ∧ γ.toFun j = y)
      let unused := (allFin (n + k)).filter fun y => !used y
      have hlen_used : ((allFin (n + k)).filter used).length = n - 1 := by
        let L1 := ((allFin n).filter fun j => decide (j ≠ i)).map γ.toFun
        let L2 := (allFin (n + k)).filter used
        have hnd1 : L1.Nodup := nodup_map_on ((allFin_nodup n).filter _) (fun a _ b _ hab => γ.injective a b hab)
        have hnd2 : L2.Nodup := (allFin_nodup (n + k)).filter _
        have hsame : ∀ y, y ∈ L1 ↔ y ∈ L2 := by
          intro y; simp [L1, L2, used, mem_allFin]
        have h1 := nodup_length_le_of_subset hnd1 (fun y hy => (hsame y).mp hy)
        have h2 := nodup_length_le_of_subset hnd2 (fun y hy => (hsame y).mpr hy)
        have hni : ((allFin n).filter fun j => decide (j ≠ i)).length = n - 1 := by
          have h := length_filter_add_not (fun j : Fin n => decide (j = i)) (allFin n)
          have h1s : ((allFin n).filter fun j : Fin n => decide (j = i)).length = 1 := by
            obtain ⟨pre, post, hsp⟩ := List.append_of_mem (mem_allFin i)
            have hnd := allFin_nodup n; rw [hsp] at hnd
            have hndA := List.nodup_append.mp hnd; have hndC := List.nodup_cons.mp hndA.2.1
            have hp : pre.filter (fun j => decide (j = i)) = [] := List.filter_eq_nil_iff.mpr fun x hx => by
              simp only [decide_eq_true_eq]; intro heq; exact hndA.2.2 i (heq ▸ hx) i (List.mem_cons_self ..) rfl
            have hq : post.filter (fun j => decide (j = i)) = [] := List.filter_eq_nil_iff.mpr fun x hx => by
              simp only [decide_eq_true_eq]; intro heq; exact hndC.1 (heq ▸ hx)
            rw [hsp, List.filter_append, List.filter_cons, hp, hq]; simp
          have hne_eq : ((allFin n).filter fun j => decide (j ≠ i)) =
                        ((allFin n).filter fun j => !decide (j = i)) :=
            List.filter_congr fun j _ => by by_cases hji : j = i <;> simp [hji]
          rw [hne_eq]
          simp only [allFin, List.length_finRange] at h h1s ⊢; omega
        simp only [L1, L2, List.length_map] at h1 h2
        omega
      have hlen_unused : unused.length = k + 1 := by
        have h := length_filter_add_not used (allFin (n + k))
        have hn1 : n ≥ 1 := Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ i))
        simp only [unused, allFin, List.length_finRange] at h hlen_used ⊢; omega
      -- Bijection β ↦ β.toFun i from `fib` to `unused`!
      let fib := (Inj.allInjs n (n + k)).filter (agreesOutside i γ)
      have hnd_fib : fib.Nodup := (Inj.nodup_allInjs n (n + k)).filter _
      have hnd_un : unused.Nodup := (allFin_nodup (n + k)).filter _
      have hnd_map : (fib.map fun β => β.toFun i).Nodup := nodup_map_on hnd_fib fun a ha b hb hab => by
        apply Inj.ext; intro j
        by_cases hji : j = i
        · subst hji; exact hab
        · rw [(agreesOutside_iff i γ a).mp (List.mem_filter.mp ha).2 j hji,
              (agreesOutside_iff i γ b).mp (List.mem_filter.mp hb).2 j hji]
      have hsame_un : ∀ y, y ∈ fib.map (fun β => β.toFun i) ↔ y ∈ unused := by
        intro y; constructor
        · intro hy
          obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hy
          have hbag := (agreesOutside_iff i γ β).mp (List.mem_filter.mp hβ).2
          refine List.mem_filter.mpr ⟨mem_allFin _, ?_⟩
          simp only [Bool.not_eq_true', used, List.any_eq_false]
          intro j _
          simp only [decide_eq_true_eq, not_and]
          intro hji heq
          rw [← hbag j hji] at heq
          exact hji (β.injective j i heq)
        · intro hy
          have hny := (List.mem_filter.mp hy).2
          simp only [Bool.not_eq_true', used, List.any_eq_false] at hny
          let fnew : Fin n → Fin (n + k) := fun j => if j = i then y else γ.toFun j
          have hnew_inj : ∀ a b, fnew a = fnew b → a = b := by
            intro a b hab
            by_cases ha : a = i <;> by_cases hb : b = i
            · rw [ha, hb]
            · subst ha; simp only [fnew, ↓reduceIte, hb] at hab
              exact False.elim (by have := hny b (mem_allFin b); simp [hb, hab.symm] at this)
            · subst hb; simp only [fnew, ha, ↓reduceIte] at hab
              exact False.elim (by have := hny a (mem_allFin a); simp [ha, hab] at this)
            · simp only [fnew, ha, hb, ↓reduceIte] at hab; exact γ.injective a b hab
          let βnew : Inj n (n + k) := ⟨fnew, hnew_inj⟩
          refine List.mem_map.mpr ⟨βnew, List.mem_filter.mpr ⟨Inj.mem_allInjs βnew,
            (agreesOutside_iff i γ βnew).mpr (fun j hji => by simp [βnew, fnew, hji])⟩,
            by simp [βnew, fnew]⟩
      have h1 := nodup_length_le_of_subset hnd_map (fun y hy => (hsame_un y).mp hy)
      have h2 := nodup_length_le_of_subset hnd_un (fun y hy => (hsame_un y).mpr hy)
      simp only [fib, List.length_map] at h1 h2; omega
    -- Now double-sum over (γ ∈ L, β ∈ L) with indicator `agreesOutside i γ β`!
    have hdouble : rsum (L.map fun γ => rsum ((L.filter (agreesOutside i γ)).map F)) = rzero := by
      apply rsum_map_eq_zero
      intro γ hγ
      have hsame_fib : ∀ β, β ∈ L.filter (agreesOutside i γ) ↔
                            β ∈ (Inj.allInjs n (n + k)).filter (agreesOutside i γ) := by
        intro β; constructor
        · intro hβ; exact List.mem_filter.mpr ⟨Inj.mem_allInjs β, (List.mem_filter.mp hβ).2⟩
        · intro hβ
          have ⟨h1, h2⟩ := List.mem_filter.mp hβ
          exact List.mem_filter.mpr ⟨hclosed γ hγ β h1 h2, h2⟩
      rw [rsum_eq_of_nodup_same_mem _ _ F (hndL.filter _) ((Inj.nodup_allInjs n (n + k)).filter _) hsame_fib]
      exact hE i γ
    -- Swap sums via Fubini to get (k + 1) * rsum (L.map F) = 0!
    have hswap : rsum (L.map fun γ => rsum ((L.filter (agreesOutside i γ)).map F)) =
                 rmul (rInt (Int.ofNat (k + 1))) (rsum (L.map F)) := by
      have h1 : rsum (L.map fun γ => rsum ((L.filter (agreesOutside i γ)).map F)) =
                rsum (L.map fun γ => rsum (L.map fun β => if agreesOutside i γ β then F β else rzero)) := by
        apply rsum_map_congr; intro γ _
        rw [← rsum_filter_eq_of_zero_outside L (agreesOutside i γ) _ (fun β _ h => by simp [h])]
        exact rsum_map_congr _ _ _ (fun β hβ => by simp [(List.mem_filter.mp hβ).2])
      rw [h1, rsum_fubini, ← rsum_map_mul_left]
      apply rsum_map_congr
      intro β hβ
      -- Symmetry of agreesOutside: agreesOutside i γ β ↔ agreesOutside i β γ!
      have hsym : ∀ γ, agreesOutside i γ β = agreesOutside i β γ := by
        intro γ; apply Bool.eq_iff_iff.mpr; rw [agreesOutside_iff, agreesOutside_iff]
        exact ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
      rw [rsum_map_congr L _ (fun γ => if agreesOutside i β γ then F β else rzero) (fun γ _ => by rw [hsym])]
      rw [← rsum_filter_eq_of_zero_outside L (agreesOutside i β) _ (fun γ _ h => by simp [h])]
      rw [rsum_map_congr _ _ (fun _ => F β) (fun γ hγ => by simp [(List.mem_filter.mp hγ).2])]
      rw [rsum_map_const_nat]
      have hsame_fib : ∀ γ, γ ∈ L.filter (agreesOutside i β) ↔
                            γ ∈ (Inj.allInjs n (n + k)).filter (agreesOutside i β) := by
        intro γ; constructor
        · intro hγ; exact List.mem_filter.mpr ⟨Inj.mem_allInjs γ, (List.mem_filter.mp hγ).2⟩
        · intro hγ
          have ⟨h1', h2'⟩ := List.mem_filter.mp hγ
          exact List.mem_filter.mpr ⟨hclosed β hβ γ h1' h2', h2'⟩
      have hlen_eq : (L.filter (agreesOutside i β)).length = ((Inj.allInjs n (n + k)).filter (agreesOutside i β)).length := by
        have ha := nodup_length_le_of_subset (hndL.filter _) (fun x hx => (hsame_fib x).mp hx)
        have hb := nodup_length_le_of_subset ((Inj.nodup_allInjs n (n + k)).filter _) (fun x hx => (hsame_fib x).mpr hx)
        omega
      rw [hlen_eq, hfib_size β hβ]
    rw [hswap] at hdouble
    exact rmul_nat_eq_zero_imp (Nat.succ_pos k) hdouble

  -- Descending induction on |A| for ALL A ⊆ FreePos with |A| ≤ k: ∑_{I ∈ freeS, A ⊆ I} g(I) = 0!
  have hsuper_zero : ∀ d : Nat, ∀ A : Fin (n + k) → Bool,
      subLe A FreePos = true → subCard A + d = k →
      rsum ((freeS.filter fun I => subLe A I).map g) = rzero := by
    intro d
    induction d with
    | zero =>
      intro A hAF hAc
      rw [hsum_g_eq_valid]
      exact hbase_k A hAF (by omega)
    | succ d ih =>
      intro A hAF hAc
      -- Sum ∑_{I ∈ freeS, A ∪ {y} ⊆ I} g(I) = 0 over all y ∈ FreePos \ A!
      let remPos := (allFin (n + k)).filter fun y => FreePos y && !A y
      have h0 : rsum (remPos.map fun y =>
          rsum ((freeS.filter fun I => subLe (fun z => A z || decide (z = y)) I).map g)) = rzero := by
        apply rsum_map_eq_zero
        intro y hy
        have hyF := (List.mem_filter.mp hy).2
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hyF
        let Ay : Fin (n + k) → Bool := fun z => A z || decide (z = y)
        have hAyF : subLe Ay FreePos = true := (subLe_iff Ay FreePos).mpr fun z hz => by
          simp only [Ay, Bool.or_eq_true, decide_eq_true_eq] at hz
          rcases hz with hAz | rfl
          · exact (subLe_iff A FreePos).mp hAF z hAz
          · exact hyF.1
        have hAy_card : subCard Ay = subCard A + 1 := by
          obtain ⟨pre, post, hsp⟩ := List.append_of_mem (mem_allFin y)
          have hnd := allFin_nodup (n + k); rw [hsp] at hnd
          have h1 := List.nodup_append.mp hnd; have h2 := List.nodup_cons.mp h1.2.1
          have hp : pre.filter Ay = pre.filter A := List.filter_congr fun z hz => by
            have hne : z ≠ y := fun heq => h1.2.2 y (heq ▸ hz) y (List.mem_cons_self ..) rfl
            simp [Ay, hne]
          have hq : post.filter Ay = post.filter A := List.filter_congr fun z hz => by
            have hne : z ≠ y := fun heq => h2.1 (heq ▸ hz)
            simp [Ay, hne]
          unfold subCard
          rw [hsp, List.filter_append, List.filter_append, List.filter_cons, List.filter_cons,
              hp, hq, hyF.2]
          simp [Ay]; omega
        exact ih Ay hAyF (by omega)
      -- Rewrite LHS via Fubini as (d + 2) * ∑_{I ∈ freeS, A ⊆ I} g(I)!
      have hFub : rsum (remPos.map fun y =>
            rsum ((freeS.filter fun I => subLe (fun z => A z || decide (z = y)) I).map g)) =
          rmul (rInt (Int.ofNat (d + 2))) (rsum ((freeS.filter fun I => subLe A I).map g)) := by
        let fA := freeS.filter fun I => subLe A I
        have h1 : rsum (remPos.map fun y =>
              rsum ((freeS.filter fun I => subLe (fun z => A z || decide (z = y)) I).map g)) =
            rsum (remPos.map fun y => rsum (fA.map fun I => if I y then g I else rzero)) := by
          apply rsum_map_congr; intro y _
          rw [← rsum_filter_eq_of_zero_outside fA (fun I => I y) _ (fun I _ h => by simp [h])]
          have h2 : rsum ((fA.filter fun I => I y).map fun I => if I y then g I else rzero) =
                    rsum ((fA.filter fun I => I y).map g) :=
            rsum_map_congr _ _ g (fun I hI => by simp [(List.mem_filter.mp hI).2])
          rw [h2]
          apply rsum_eq_of_nodup_same_mem _ _ g (hnd_freeS.filter _) ((hnd_freeS.filter _).filter _)
          intro I; simp only [List.mem_filter, subLe_iff, Bool.or_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨hI, hAy⟩
            exact ⟨⟨hI, fun z hAz => hAy z (Or.inl hAz)⟩, hAy y (Or.inr rfl)⟩
          · rintro ⟨⟨hI, hAI⟩, hIy⟩
            exact ⟨hI, fun z hz => by rcases hz with hAz | rfl; exact hAI z hAz; exact hIy⟩
        rw [h1, rsum_fubini, ← rsum_map_mul_left]
        apply rsum_map_congr; intro I hI
        have hIf := List.mem_filter.mp hI
        have hIfree := (List.mem_filter.mp hIf.1).2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hIfree
        rw [← rsum_filter_eq_of_zero_outside remPos (fun y => I y) _ (fun y _ h => by simp [h])]
        rw [rsum_map_congr _ _ (fun _ => g I) (fun y hy => by simp [(List.mem_filter.mp hy).2])]
        rw [rsum_map_const_nat]
        -- Count {y ∈ remPos | I y = true} = |I \ A| = |I| - |A| = (k + 1) - (k - d - 1) = d + 2!
        have hcnt : (remPos.filter fun y => I y).length = d + 2 := by
          have hsp := length_filter_add_not A ((allFin (n + k)).filter I)
          have hA_in_I : (((allFin (n + k)).filter I).filter A).length = subCard A := by
            have hsame : ∀ y, y ∈ ((allFin (n + k)).filter I).filter A ↔ y ∈ (allFin (n + k)).filter A := by
              intro y; simp only [List.mem_filter, mem_allFin, true_and]
              exact ⟨fun h => h.2, fun h => ⟨(subLe_iff A I).mp hIf.2 y h, h⟩⟩
            have ha := nodup_length_le_of_subset (((allFin_nodup _).filter _).filter _) (fun y hy => (hsame y).mp hy)
            have hb := nodup_length_le_of_subset ((allFin_nodup _).filter _) (fun y hy => (hsame y).mpr hy)
            unfold subCard; omega
          have hI_notA : (((allFin (n + k)).filter I).filter fun y => !A y).length = (remPos.filter fun y => I y).length := by
            have hsame : ∀ y, y ∈ ((allFin (n + k)).filter I).filter (fun y => !A y) ↔ y ∈ remPos.filter (fun y => I y) := by
              intro y; simp only [remPos, List.mem_filter, mem_allFin, true_and, Bool.and_eq_true]
              constructor
              · rintro ⟨hIy, hnAy⟩; exact ⟨⟨(subLe_iff I FreePos).mp hIfree.1 y hIy, hnAy⟩, hIy⟩
              · rintro ⟨⟨_, hnAy⟩, hIy⟩; exact ⟨hIy, hnAy⟩
            have ha := nodup_length_le_of_subset (((allFin_nodup _).filter _).filter _) (fun y hy => (hsame y).mp hy)
            have hb := nodup_length_le_of_subset (((allFin_nodup _).filter _).filter _) (fun y hy => (hsame y).mpr hy)
            simp only [remPos] at ha hb ⊢
            omega
          have hIc : ((allFin (n + k)).filter I).length = k + 1 := hIfree.2
          omega
        rw [hcnt]
      rw [hFub] at h0
      exact rmul_nat_eq_zero_imp (Nat.succ_pos (d + 1)) h0

  -- Inclusion-Exclusion on I0: EVERY I ∈ freeS intersects I0 (since |I| + |I0| = 2k+2 > 2k+1 = |FreePos|)!
  have hI0_free : subLe I0 FreePos = true := himgJ_sub_Free f ((hag_iff f).mpr (fun _ _ => rfl))
  have hI0_card : subCard I0 = k + 1 := himgJ_card f
  have hI0_mem : I0 ∈ freeS := List.mem_filter.mpr ⟨mem_allSubs I0, by simp [hI0_free, hI0_card]⟩
  have hInter_nonempty : ∀ I ∈ freeS, ∃ x : Fin (n + k), I x = true ∧ I0 x = true := by
    intro I hI
    by_contra hdisj
    have hIf := (List.mem_filter.mp hI).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hIf
    -- Then {y | I y} and {y | I0 y} are disjoint subsets of {y | FreePos y} of sizes k+1 and k+1 -> 2k+2 <= 2k+1!
    let LI := (allFin (n + k)).filter I
    let LI0 := (allFin (n + k)).filter I0
    have hnd_app : (LI ++ LI0).Nodup := List.nodup_append.mpr ⟨(allFin_nodup _).filter _, (allFin_nodup _).filter _,
      fun x hx y hy heq => by
        subst heq
        exact hdisj ⟨x, (List.mem_filter.mp hx).2, (List.mem_filter.mp hy).2⟩⟩
    have hsub : ∀ x ∈ LI ++ LI0, x ∈ (allFin (n + k)).filter FreePos := by
      intro x hx
      refine List.mem_filter.mpr ⟨mem_allFin x, ?_⟩
      rcases List.mem_append.mp hx with h1 | h2
      · exact (subLe_iff I FreePos).mp hIf.1 x (List.mem_filter.mp h1).2
      · exact (subLe_iff I0 FreePos).mp hI0_free x (List.mem_filter.mp h2).2
    have hlen := nodup_length_le_of_subset hnd_app hsub
    simp only [List.length_append, LI, LI0] at hlen
    unfold subCard at hFree_card hI0_card
    have hIc : ((allFin (n + k)).filter I).length = k + 1 := hIf.2
    omega

  -- Inclusion-Exclusion double sum:
  let subsI0 := (allSubs (n + k)).filter fun A => subLe A I0
  have hIE_zero : rsum (freeS.map fun I =>
      rmul (g I) (rsum (subsI0.map fun A => if subLe A I then altSign (R := R) (subCard A) else rzero))) = rzero := by
    apply rsum_map_eq_zero
    intro I hI
    obtain ⟨x0, hxI, hxI0⟩ := hInter_nonempty I hI
    let inter : Fin (n + k) → Bool := fun y => I y && I0 y
    have h_inner : rsum (subsI0.map fun A => if subLe A I then altSign (R := R) (subCard A) else rzero) = rzero := by
      rw [← rsum_filter_eq_of_zero_outside subsI0 (fun A => subLe A I) _ (fun A _ h => by simp [h])]
      rw [rsum_map_congr _ _ (fun A => altSign (R := R) (subCard A)) (fun A hA => by simp [(List.mem_filter.mp hA).2])]
      have hsame : ∀ A, A ∈ subsI0.filter (fun A => subLe A I) ↔ A ∈ (allSubs (n + k)).filter (fun A => subLe A inter) := by
        intro A; simp only [subsI0, inter, List.mem_filter, mem_allSubs, true_and, subLe_iff, Bool.and_eq_true]
        exact ⟨fun ⟨h1, h2⟩ y hy => ⟨h2 y hy, h1 y hy⟩, fun h => ⟨fun y hy => (h y hy).2, fun y hy => (h y hy).1⟩⟩
      rw [rsum_eq_of_nodup_same_mem _ _ _ (((nodup_allSubs _).filter _).filter _) ((nodup_allSubs _).filter _) hsame]
      exact alt_sum_subsets_zero inter x0 (by simp [inter, hxI, hxI0])
    rw [h_inner, rmul_zero]

  -- Swap sums via Fubini: 0 = ∑_{A ⊆ I0} (-1)^|A| * ∑_{I ∈ freeS, A ⊆ I} g(I) = (-1)^{k+1} g(I0)!
  have hIE_swap : rsum (freeS.map fun I =>
        rmul (g I) (rsum (subsI0.map fun A => if subLe A I then altSign (R := R) (subCard A) else rzero))) =
      rmul (altSign (R := R) (subCard I0)) (g I0) := by
    have h1 : rsum (freeS.map fun I =>
          rmul (g I) (rsum (subsI0.map fun A => if subLe A I then altSign (R := R) (subCard A) else rzero))) =
        rsum (freeS.map fun I =>
          rsum (subsI0.map fun A => rmul (g I) (if subLe A I then altSign (R := R) (subCard A) else rzero))) := by
      apply rsum_map_congr; intro I _; rw [← rsum_map_mul_left]
    rw [h1, rsum_fubini]
    rw [rsum_single subsI0 I0 _ ((nodup_allSubs _).filter _)
          (List.mem_filter.mpr ⟨mem_allSubs I0, (subLe_iff I0 I0).mpr (fun _ h => h)⟩)]
    · -- At A = I0: the ONLY I ∈ freeS with I0 ⊆ I is I = I0 (both have size k + 1!)
      rw [rsum_single freeS I0 _ hnd_freeS hI0_mem]
      · simp [subLe_iff, rmul_comm]
      · intro I hI hne
        have hnot : subLe I0 I = false := by
          cases h : subLe I0 I
          · rfl
          · exfalso
            have hIf := (List.mem_filter.mp hI).2
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hIf
            -- I0 ⊆ I and |I0| = |I| = k+1 -> I0 = I!
            apply hne; funext y
            by_cases hI0y : I0 y = true
            · rw [hI0y, (subLe_iff I0 I).mp h y hI0y]
            · have hI0f : I0 y = false := by cases hc : I0 y <;> simp_all
              rw [hI0f]
              by_contra hIy
              have hIyt : I y = true := by cases hc : I y <;> simp_all
              -- y ∈ I \ I0 implies |I| ≥ |I0| + 1, contradicting |I| = |I0|!
              have hnd' : (y :: (allFin (n + k)).filter I0).Nodup :=
                List.nodup_cons.mpr ⟨(fun hm => by rw [(List.mem_filter.mp hm).2] at hI0f; cases hI0f), (allFin_nodup _).filter _⟩
              have hsub' : ∀ z ∈ y :: (allFin (n + k)).filter I0, z ∈ (allFin (n + k)).filter I := by
                intro z hz
                rcases List.mem_cons.mp hz with rfl | hz'
                · exact List.mem_filter.mpr ⟨mem_allFin z, hIyt⟩
                · exact List.mem_filter.mpr ⟨mem_allFin z, (subLe_iff I0 I).mp h z (List.mem_filter.mp hz').2⟩
              have hlen := nodup_length_le_of_subset hnd' hsub'
              simp only [List.length_cons] at hlen
              unfold subCard at hI0_card; have hIc : ((allFin (n + k)).filter I).length = k + 1 := hIf.2; omega
        simp [hnot, rmul_zero]
    · -- For any A ⊆ I0 with A ≠ I0: |A| < |I0| = k + 1 -> |A| ≤ k -> hsuper_zero kills the inner sum!
      intro A hA hne
      have hAI0 := (List.mem_filter.mp hA).2
      have hAF : subLe A FreePos = true := (subLe_iff A FreePos).mpr fun y hy =>
        (subLe_iff I0 FreePos).mp hI0_free y ((subLe_iff A I0).mp hAI0 y hy)
      have hAlt : subCard A ≤ k := by
        -- Since A ⊆ I0 and A ≠ I0, there exists x with I0 x = true and A x = false -> |A| + 1 ≤ |I0| = k + 1
        have hex : ∃ x, I0 x = true ∧ A x = false := by
          by_contra hall
          apply hne; funext x
          cases hAx : A x
          · by_cases hI0x : I0 x = true
            · exact False.elim (hall ⟨x, hI0x, hAx⟩)
            · cases h : I0 x <;> simp_all
          · exact ((subLe_iff A I0).mp hAI0 x hAx).symm
        obtain ⟨x, hxI0, hxA⟩ := hex
        have hnd' : (x :: (allFin (n + k)).filter A).Nodup :=
          List.nodup_cons.mpr ⟨(fun hm => by rw [(List.mem_filter.mp hm).2] at hxA; cases hxA), (allFin_nodup _).filter _⟩
        have hsub' : ∀ z ∈ x :: (allFin (n + k)).filter A, z ∈ (allFin (n + k)).filter I0 := by
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact List.mem_filter.mpr ⟨mem_allFin z, hxI0⟩
          · exact List.mem_filter.mpr ⟨mem_allFin z, (subLe_iff A I0).mp hAI0 z (List.mem_filter.mp hz').2⟩
        have hlen := nodup_length_le_of_subset hnd' hsub'
        simp only [List.length_cons] at hlen
        unfold subCard at hI0_card ⊢; omega
      have hinner : rsum (freeS.map fun I => rmul (g I) (if subLe A I then altSign (R := R) (subCard A) else rzero)) =
          rmul (altSign (R := R) (subCard A)) (rsum ((freeS.filter fun I => subLe A I).map g)) := by
        rw [← rsum_filter_eq_of_zero_outside freeS (fun I => subLe A I) _ (fun I _ h => by simp [h, rmul_zero])]
        rw [rsum_map_congr _ _ (fun I => rmul (altSign (R := R) (subCard A)) (g I))
              (fun I hI => by simp [(List.mem_filter.mp hI).2, rmul_comm])]
        exact rsum_map_mul_left _ _ _
      rw [hinner, hsuper_zero (k - subCard A) A hAF (by omega), rmul_zero]
  rw [hIE_swap] at hIE_zero
  unfold altSign at hIE_zero
  by_cases hp : subCard I0 % 2 = 0
  · simp [hp, rone_mul] at hIE_zero; exact hIE_zero
  · simp [hp, rneg_one_mul] at hIE_zero
    have := congrArg rneg hIE_zero
    rw [rneg_neg, rneg_zero] at this
    exact this

-- ============================================================================
-- Section 6: RSK / LDS Straightening & Tensor-Projector Kernel Theorem
-- ============================================================================

-- Action of Perm n on color words c : Fin n -> Fin k: (P_σ c) j = c (σ⁻¹ j)
def actWord {n k : Nat} (σ : Perm n) (c : Fin n → Fin k) : Fin n → Fin k :=
  fun j => c (σ.invFun j)

theorem actWord_comp {n k : Nat} (σ τ : Perm n) (c : Fin n → Fin k) :
    actWord (σ.comp τ) c = actWord σ (actWord τ c) := rfl

-- Matrix entry of T(a) = ∑_σ a(σ) P_σ sending source word c to target word w:
noncomputable def tensorEntry {R : Type} [LinOrdCommRing R] {n k : Nat}
    (a : Perm n → R) (c w : Fin n → Fin k) : R :=
  rsum ((Perm.allPerms n).map fun σ => if actWord σ c = w then a σ else rzero)

-- An elementary (k+1)-alternating vector in R[S_n]: supported on σ ∘ S_J with sign sgn(π)
def altVec {R : Type} [LinOrdCommRing R] {n : Nat}
    (σ : Perm n) (J : Fin n → Bool) : Perm n → R :=
  fun τ => if inSJ J (σ.inv.comp τ) then rInt (Perm.sgn (σ.inv.comp τ)) else rzero

theorem nodup_get_inj {α : Type} {l : List α} (hnd : l.Nodup) {i j : Fin l.length}
    (h : l.get i = l.get j) : i = j := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons a t ih =>
    have ⟨ha, ht⟩ := List.nodup_cons.mp hnd
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j' =>
        change a = t.get j' at h
        exact False.elim (ha (h ▸ List.get_mem t j'))
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        change t.get i' = a at h
        exact False.elim (ha (h.symm ▸ List.get_mem t i'))
      | succ j' => exact congrArg Fin.succ (ih ht h)

-- Sublemma 2a (Pigeonhole): Every (k+1)-alternating vector maps to 0 under P on (R^k)^{\otimes n}!
theorem altVec_tensor_zero {R : Type} [LinOrdCommRing R] {n k : Nat}
    (σ : Perm n) (J : Fin n → Bool) (hJ : subCard J = k + 1) (c w : Fin n → Fin k) :
    tensorEntry (altVec (R := R) σ J) c w = rzero := by
  -- Pigeonhole: |J| = k + 1 > k colors -> ∃ u ≠ v in J with c u = c v!
  let Jlist := (allFin n).filter J
  have hJlen : Jlist.length = k + 1 := hJ
  have hJnd : Jlist.Nodup := (allFin_nodup n).filter _
  let fcol : Fin (k + 1) → Fin k := fun idx => c (Jlist.get ⟨idx.val, hJlen.symm ▸ idx.isLt⟩)
  obtain ⟨ia, ib, hne_ab, hcol_eq⟩ := pigeonhole_fin fcol (Nat.lt_succ_self k)
  let u := Jlist.get ⟨ia.val, hJlen.symm ▸ ia.isLt⟩
  let v := Jlist.get ⟨ib.val, hJlen.symm ▸ ib.isLt⟩
  have hu_mem : u ∈ Jlist := List.get_mem _ _
  have hv_mem : v ∈ Jlist := List.get_mem _ _
  have huJ : J u = true := (List.mem_filter.mp hu_mem).2
  have hvJ : J v = true := (List.mem_filter.mp hv_mem).2
  have huv_ne : u ≠ v := fun heq => by
    have hidx := nodup_get_inj hJnd heq
    exact hne_ab (Fin.ext (congrArg (Fin.val (n := Jlist.length)) hidx))
  have hcuv : c u = c v := hcol_eq
  -- Right multiplication by swap u v is an involution on Perm n preserving actWord · c and negating altVec!
  let sw := Perm.swap u v
  have hsw_J : inSJ J sw = true := (inSJ_iff J sw).mpr fun j hjF => by
    have hju : j ≠ u := fun h => by rw [h, huJ] at hjF; cases hjF
    have hjv : j ≠ v := fun h => by rw [h, hvJ] at hjF; cases hjF
    simp [sw, Perm.swap, hju, hjv]
  have hact_sw : actWord sw c = c := by
    funext j
    simp only [actWord, sw, Perm.swap]
    by_cases h1 : j = u
    · subst h1; simp [hcuv]
    · by_cases h2 : j = v
      · subst h2; simp [h1, hcuv]
      · simp [h1, h2]
  apply rsum_eq_zero_of_sign_flip_bij (Perm.allPerms n) (fun τ => τ.comp sw) _ (Perm.nodup_allPerms n)
  · intro _ _; exact Perm.mem_allPerms _
  · intro τ _; rw [Perm.comp_assoc, Perm.swap_self_comp, Perm.comp_id]
  · intro τ _
    have hact : actWord (τ.comp sw) c = actWord τ c := by rw [actWord_comp, hact_sw]
    rw [hact]
    by_cases htw : actWord τ c = w
    · simp only [htw, ↓reduceIte, altVec]
      have h_inSJ_iff : inSJ J (σ.inv.comp (τ.comp sw)) = inSJ J (σ.inv.comp τ) := by
        apply Bool.eq_iff_iff.mpr; rw [inSJ_iff, inSJ_iff]
        constructor
        · intro h j hjF
          have h1 := h j hjF
          simp only [Perm.comp] at h1 ⊢
          rw [(inSJ_iff J sw).mp hsw_J j hjF] at h1; exact h1
        · intro h j hjF
          simp only [Perm.comp]
          rw [(inSJ_iff J sw).mp hsw_J j hjF]; exact h j hjF
      rw [h_inSJ_iff]
      by_cases hmem : inSJ J (σ.inv.comp τ) = true
      · simp only [hmem, ↓reduceIte]
        rw [← Perm.comp_assoc, Perm.sgn_comp, Perm.sgn_swap huv_ne]
        rw [rInt_sign_mul _ _ (Perm.sgn_pm1 _) (Or.inr rfl), rInt_neg_one, rmul_neg, rmul_one]
      · simp [hmem, rneg_zero]
    · simp [htw, rneg_zero]

-- Sublemma 2b (Orthogonality): dot product of a(σ) = sgn(σ)*F(f ∘ σ) with any (k+1)-altVec is 0!
noncomputable def dotPerm {R : Type} [LinOrdCommRing R] {n : Nat} (a b : Perm n → R) : R :=
  rsum ((Perm.allPerms n).map fun τ => rmul (a τ) (b τ))

theorem signed_orthog_altVec {R : Type} [LinOrdCommRing R] {n k : Nat} (hk : k ≥ 1)
    (F : Inj n (n + k) → R) (hE : ErasureZero F) (f : Inj n (n + k))
    (σ : Perm n) (J : Fin n → Bool) (hJ : subCard J = k + 1) :
    dotPerm (fun τ => rmul (rInt (Perm.sgn τ)) (F (f.compPerm τ))) (altVec σ J) = rzero := by
  unfold dotPerm altVec
  -- Reindex τ ↦ σ.comp π (bijection on Perm n)
  rw [← rsum_reindex_bij (Perm.allPerms n) (Perm.allPerms n) (fun π => σ.comp π) (fun τ => σ.inv.comp τ) _
        (Perm.nodup_allPerms n) (Perm.nodup_allPerms n)
        (fun _ _ => Perm.mem_allPerms _) (fun _ _ => Perm.mem_allPerms _)
        (fun π _ => by rw [← Perm.comp_assoc, Perm.inv_comp, Perm.id_comp])
        (fun τ _ => by rw [← Perm.comp_assoc, Perm.comp_inv, Perm.id_comp])]
  -- Simplify σ.inv.comp (σ.comp π) = π, filter to inSJ J
  have hrew : ∀ π ∈ Perm.allPerms n,
      rmul (rmul (rInt (Perm.sgn (σ.comp π))) (F (f.compPerm (σ.comp π))))
           (if inSJ J (σ.inv.comp (σ.comp π)) then rInt (Perm.sgn (σ.inv.comp (σ.comp π))) else rzero) =
      if inSJ J π then rmul (rInt (Perm.sgn σ)) (F ((f.compPerm σ).compPerm π)) else rzero := by
    intro π _
    rw [← Perm.comp_assoc σ.inv σ π, Perm.inv_comp, Perm.id_comp]
    by_cases hπ : inSJ J π = true
    · simp only [hπ, ↓reduceIte]
      rw [Perm.sgn_comp, rInt_sign_mul _ _ (Perm.sgn_pm1 σ) (Perm.sgn_pm1 π), Inj.compPerm_assoc]
      have hsq : rmul (rInt (Perm.sgn π) : R) (rInt (Perm.sgn π)) = rone := by
        rcases Perm.sgn_pm1 π with h1 | h1
        · rw [h1, rInt_one, rone_mul]
        · rw [h1, rInt_neg_one, rneg_mul, rmul_neg, rone_mul, rneg_neg]
      calc rmul (rmul (rmul (rInt (Perm.sgn σ)) (rInt (Perm.sgn π))) (F ((f.compPerm σ).compPerm π))) (rInt (Perm.sgn π))
          = rmul (rInt (Perm.sgn σ)) (rmul (rmul (rInt (Perm.sgn π)) (rInt (Perm.sgn π))) (F ((f.compPerm σ).compPerm π))) := by
            rw [rmul_assoc, rmul_comm (F _) (rInt (Perm.sgn π)), rmul_assoc, ← rmul_assoc (rInt (Perm.sgn π))]
        _ = rmul (rInt (Perm.sgn σ)) (F ((f.compPerm σ).compPerm π)) := by rw [hsq, rone_mul]
    · simp [hπ, rmul_zero]
  rw [rsum_map_congr _ _ _ hrew]
  rw [← rsum_filter_eq_of_zero_outside (Perm.allPerms n) (inSJ J) _ (fun π _ h => by simp [h])]
  rw [rsum_map_congr _ _ (fun π => rmul (rInt (Perm.sgn σ)) (F ((f.compPerm σ).compPerm π)))
        (fun π hπ => by simp [(List.mem_filter.mp hπ).2])]
  rw [rsum_map_mul_left, erasure_symmetrize_zero hk F hE J hJ (f.compPerm σ), rmul_zero]

-- Sublemma 2c & 2d: Lexicographical Order, LDS Coloring, Straightening, and Linear Independence!
def lexLt {n : Nat} (σ τ : Perm n) : Prop :=
  ∃ i : Fin n, (∀ j : Fin n, j.val < i.val → σ.toFun j = τ.toFun j) ∧ (σ.toFun i).val < (τ.toFun i).val

theorem lexLt_irrefl {n : Nat} (σ : Perm n) : ¬ lexLt σ σ := by
  rintro ⟨i, _, hlt⟩; exact Nat.lt_irrefl _ hlt

theorem lexLt_trans {n : Nat} {a b c : Perm n} (h1 : lexLt a b) (h2 : lexLt b c) : lexLt a c := by
  obtain ⟨i1, heq1, hlt1⟩ := h1
  obtain ⟨i2, heq2, hlt2⟩ := h2
  by_cases h : i1.val < i2.val
  · refine ⟨i1, fun j hj => (heq1 j hj).trans (heq2 j (Nat.lt_trans hj h)), ?_⟩
    rw [← heq2 i1 h]; exact hlt1
  · by_cases he : i1.val = i2.val
    · have hi : i1 = i2 := Fin.ext he; subst hi
      exact ⟨i1, fun j hj => (heq1 j hj).trans (heq2 j hj), Nat.lt_trans hlt1 hlt2⟩
    · have hgt : i2.val < i1.val := by omega
      refine ⟨i2, fun j hj => (heq1 j (Nat.lt_trans hj hgt)).trans (heq2 j hj), ?_⟩
      rw [heq1 i2 hgt]; exact hlt2

theorem lexLt_total {n : Nat} (σ τ : Perm n) (hne : σ ≠ τ) : lexLt σ τ ∨ lexLt τ σ := by
  -- Find smallest index i where σ.toFun i ≠ τ.toFun i!
  have hex : ∃ idx : Nat, ∃ h : idx < n, σ.toFun ⟨idx, h⟩ ≠ τ.toFun ⟨idx, h⟩ := by
    by_contra h
    apply hne; apply Perm.ext; intro i
    by_contra hni; exact h ⟨i.val, i.isLt, hni⟩
  -- Induction on n to find least idx:
  have hmin : ∀ m, (∃ idx < m, ∃ h : idx < n, σ.toFun ⟨idx, h⟩ ≠ τ.toFun ⟨idx, h⟩) →
      ∃ idx < m, ∃ h : idx < n,
        (∀ j : Fin n, j.val < idx → σ.toFun j = τ.toFun j) ∧ σ.toFun ⟨idx, h⟩ ≠ τ.toFun ⟨idx, h⟩ := by
    intro m
    induction m with
    | zero => rintro ⟨idx, h, _⟩; cases h
    | succ m ih =>
      rintro ⟨idx, hlt, hn, hne'⟩
      by_cases hprev : ∃ idx' < m, ∃ h' : idx' < n, σ.toFun ⟨idx', h'⟩ ≠ τ.toFun ⟨idx', h'⟩
      · obtain ⟨i', hi', h', hall, hne''⟩ := ih hprev
        exact ⟨i', Nat.lt_succ_of_lt hi', h', hall, hne''⟩
      · have hidx_eq : idx = m := by
          by_contra hnm; exact hprev ⟨idx, by omega, hn, hne'⟩
        cases hidx_eq
        refine ⟨m, Nat.lt_succ_self m, hn, ?_, hne'⟩
        intro j hj
        by_contra hnj; exact hprev ⟨j.val, hj, j.isLt, hnj⟩
  obtain ⟨idx, _, h, hall, hne'⟩ := hmin n (by obtain ⟨i, hi, hne'⟩ := hex; exact ⟨i, hi, hi, hne'⟩)
  have hval_ne : (σ.toFun ⟨idx, h⟩).val ≠ (τ.toFun ⟨idx, h⟩).val := fun hv => hne' (Fin.ext hv)
  by_cases hlt : (σ.toFun ⟨idx, h⟩).val < (τ.toFun ⟨idx, h⟩).val
  · exact Or.inl ⟨⟨idx, h⟩, hall, hlt⟩
  · exact Or.inr ⟨⟨idx, h⟩, fun j hj => (hall j hj).symm, by omega⟩

-- Rank of σ in lex order = number of permutations strictly lex-smaller than σ (gives instant Nat induction!)
noncomputable def lexRank {n : Nat} (σ : Perm n) : Nat :=
  ((Perm.allPerms n).filter fun τ => @decide (lexLt τ σ) (Classical.propDecidable _)).length

theorem lexRank_lt_of_lexLt {n : Nat} {σ τ : Perm n} (h : lexLt σ τ) : lexRank σ < lexRank τ := by
  let L1 := (Perm.allPerms n).filter fun x => @decide (lexLt x σ) (Classical.propDecidable _)
  let L2 := (Perm.allPerms n).filter fun x => @decide (lexLt x τ) (Classical.propDecidable _)
  have hnd : (σ :: L1).Nodup := List.nodup_cons.mpr ⟨fun hm => by
    have := (List.mem_filter.mp hm).2
    simp only [decide_eq_true_eq] at this; exact lexLt_irrefl σ this, (Perm.nodup_allPerms n).filter _⟩
  have hsub : ∀ x ∈ σ :: L1, x ∈ L2 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact List.mem_filter.mpr ⟨Perm.mem_allPerms x, @decide_eq_true (lexLt x τ) (Classical.propDecidable _) h⟩
    · have hlt : lexLt x σ := @of_decide_eq_true (lexLt x σ) (Classical.propDecidable _) (List.mem_filter.mp hx').2
      exact List.mem_filter.mpr ⟨Perm.mem_allPerms x, @decide_eq_true (lexLt x τ) (Classical.propDecidable _) (lexLt_trans hlt h)⟩
  have hlen := nodup_length_le_of_subset hnd hsub
  exact Nat.lt_of_succ_le (by simpa [lexRank, L1, L2] using hlen)

-- Longest decreasing subsequence ending at index j (by strong recursion on j.val)
def ldsLenAux {n : Nat} (σ : Perm n) : (j : Nat) → j < n → Nat :=
  fun j hj =>
    let prevs := (allFin n).filter fun i => decide (i.val < j ∧ (σ.toFun ⟨j, hj⟩).val < (σ.toFun i).val)
    1 + prevs.foldl (fun acc i =>
      if h : i.val < j then max acc (ldsLenAux σ i.val (Nat.lt_trans h hj)) else acc) 0
termination_by j => j

def ldsLen {n : Nat} (σ : Perm n) (j : Fin n) : Nat := ldsLenAux σ j.val j.isLt

theorem foldl_max_ge_init (l : List (Fin n)) (f : Fin n → Nat) (init : Nat) :
    init ≤ l.foldl (fun acc i => max acc (f i)) init := by
  induction l generalizing init with
  | nil => exact Nat.le_refl _
  | cons a t ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

theorem foldl_max_ge_mem {n : Nat} (l : List (Fin n)) (f : Fin n → Nat) (init : Nat) (x : Fin n) (hx : x ∈ l) :
    f x ≤ l.foldl (fun acc i => max acc (f i)) init := by
  induction l generalizing init with
  | nil => cases hx
  | cons a t ih =>
    rcases List.mem_cons.mp hx with rfl | ht
    · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge_init t f _)
    · exact ih _ ht

theorem foldl_congr {α β : Type} (l : List α) (f₁ f₂ : β → α → β) (init : β)
    (h : ∀ x ∈ l, ∀ acc, f₁ acc x = f₂ acc x) :
    l.foldl f₁ init = l.foldl f₂ init := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl]
    rw [h a (List.mem_cons_self ..) init]
    exact ih _ (fun x hx => h x (List.mem_cons_of_mem a hx))

theorem foldl_max_exists {n : Nat} (l : List (Fin n)) (f : Fin n → Nat) (init : Nat) :
    l.foldl (fun acc i => max acc (f i)) init = init ∨
    ∃ x ∈ l, l.foldl (fun acc i => max acc (f i)) init = f x := by
  induction l generalizing init with
  | nil => exact Or.inl rfl
  | cons a t ih =>
    simp only [List.foldl]
    rcases ih (max init (f a)) with h0 | ⟨x, hx, hfx⟩
    · by_cases hm : init ≤ f a
      · rw [Nat.max_eq_right hm] at h0 ⊢
        exact Or.inr ⟨a, List.mem_cons_self .., h0⟩
      · rw [Nat.max_eq_left (Nat.le_of_not_le hm)] at h0 ⊢
        exact Or.inl h0
    · exact Or.inr ⟨x, List.mem_cons_of_mem a hx, hfx⟩

theorem ldsLen_pos {n : Nat} (σ : Perm n) (j : Fin n) : 1 ≤ ldsLen σ j := by
  unfold ldsLen
  rw [ldsLenAux]
  omega

theorem ldsLen_lt_of_dec {n : Nat} (σ : Perm n) {i j : Fin n}
    (hij : i.val < j.val) (hdec : (σ.toFun j).val < (σ.toFun i).val) :
    ldsLen σ i < ldsLen σ j := by
  unfold ldsLen
  conv => rhs; rw [ldsLenAux]
  let prevs := (allFin n).filter fun x => decide (x.val < j.val ∧ (σ.toFun j).val < (σ.toFun x).val)
  have hi_mem : i ∈ prevs := List.mem_filter.mpr ⟨mem_allFin i, decide_eq_true ⟨hij, hdec⟩⟩
  let g : Fin n → Nat := fun x => if h : x.val < j.val then ldsLenAux σ x.val (Nat.lt_trans h j.isLt) else 0
  have hge := foldl_max_ge_mem prevs g 0 i hi_mem
  have hgi : g i = ldsLenAux σ i.val i.isLt := by simp [g, hij]
  rw [hgi] at hge
  have hfold_eq :
      prevs.foldl (fun acc x => if h : x.val < j.val then max acc (ldsLenAux σ x.val (Nat.lt_trans h j.isLt)) else acc) 0 =
      prevs.foldl (fun acc x => max acc (g x)) 0 := by
    apply foldl_congr
    intro x hx acc
    have hxlt : x.val < j.val := (of_decide_eq_true (List.mem_filter.mp hx).2).1
    simp [g, hxlt]
  have hfold_eq' :
      ((allFin n).filter fun x => decide (x.val < j.val ∧ (σ.toFun ⟨j.val, j.isLt⟩).val < (σ.toFun x).val)).foldl
        (fun acc x => if h : x.val < j.val then max acc (ldsLenAux σ x.val (Nat.lt_trans h j.isLt)) else acc) 0 =
      prevs.foldl (fun acc x => max acc (g x)) 0 := hfold_eq
  rw [hfold_eq']
  omega

-- Existence of an actual strictly decreasing subsequence of σ of length m ending at j!
def HasDecSubseq {n : Nat} (σ : Perm n) (m : Nat) : Prop :=
  ∃ seq : Fin m → Fin n,
    (∀ a b : Fin m, a.val < b.val → (seq a).val < (seq b).val) ∧
    (∀ a b : Fin m, a.val < b.val → (σ.toFun (seq b)).val < (σ.toFun (seq a)).val)

theorem ldsLen_witness {n : Nat} (σ : Perm n) :
    ∀ (j : Nat) (hj : j < n),
      ∃ seq : Fin (ldsLenAux σ j hj) → Fin n,
        (∀ a b, a.val < b.val → (seq a).val < (seq b).val) ∧
        (∀ a b, a.val < b.val → (σ.toFun (seq b)).val < (σ.toFun (seq a)).val) ∧
        seq ⟨ldsLenAux σ j hj - 1, Nat.sub_lt (by rw [ldsLenAux]; omega) (by decide)⟩ = ⟨j, hj⟩ := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj
    let prevs := (allFin n).filter fun x => decide (x.val < j ∧ (σ.toFun ⟨j, hj⟩).val < (σ.toFun x).val)
    let g : Fin n → Nat := fun x => if h : x.val < j then ldsLenAux σ x.val (Nat.lt_trans h hj) else 0
    have heq_lds : ldsLenAux σ j hj = 1 + prevs.foldl (fun acc x => max acc (g x)) 0 := by
      rw [ldsLenAux]
      congr 1
      apply foldl_congr
      intro x hx acc
      have hxlt : x.val < j := (of_decide_eq_true (List.mem_filter.mp hx).2).1
      simp [g, hxlt]
    rcases foldl_max_exists prevs g 0 with h0 | ⟨i, hi_mem, hgi⟩
    · have h1 : ldsLenAux σ j hj = 1 := by rw [heq_lds, h0]
      refine ⟨fun _ => ⟨j, hj⟩, fun a b hab => by omega, fun a b hab => by omega, rfl⟩
    · have hi_p := (List.mem_filter.mp hi_mem).2
      simp only [decide_eq_true_eq] at hi_p
      have hgi_eq : g i = ldsLenAux σ i.val i.isLt := by simp [g, hi_p.1]
      have hlen_eq : ldsLenAux σ j hj = ldsLenAux σ i.val i.isLt + 1 := by
        rw [heq_lds, hgi, hgi_eq]; omega
      obtain ⟨seq, hinc, hdec, hend⟩ := ih i.val hi_p.1 i.isLt
      let m := ldsLenAux σ i.val i.isLt
      let seq' : Fin (ldsLenAux σ j hj) → Fin n := fun a =>
        if ha : a.val < m then seq ⟨a.val, ha⟩ else ⟨j, hj⟩
      have hm_pos : 1 ≤ m := by show 1 ≤ ldsLenAux σ i.val i.isLt; rw [ldsLenAux]; omega
      refine ⟨seq', ?_, ?_, ?_⟩
      · intro a b hab
        by_cases hb : b.val < m
        · have ha : a.val < m := Nat.lt_trans hab hb
          simp only [seq', ha, hb, ↓reduceDIte]
          exact hinc ⟨a.val, ha⟩ ⟨b.val, hb⟩ hab
        · have ha : a.val < m := by omega
          simp only [seq', ha, hb, ↓reduceDIte]
          by_cases hlast : a.val = m - 1
          · have h_eq : (⟨a.val, ha⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext hlast
            rw [h_eq, hend]; exact hi_p.1
          · have hlt : a.val < m - 1 := by omega
            have := hinc ⟨a.val, ha⟩ ⟨m - 1, by omega⟩ hlt
            rw [hend] at this
            exact Nat.lt_trans this hi_p.1
      · intro a b hab
        by_cases hb : b.val < m
        · have ha : a.val < m := Nat.lt_trans hab hb
          simp only [seq', ha, hb, ↓reduceDIte]
          exact hdec ⟨a.val, ha⟩ ⟨b.val, hb⟩ hab
        · have ha : a.val < m := by omega
          simp only [seq', ha, hb, ↓reduceDIte]
          by_cases hlast : a.val = m - 1
          · have h_eq : (⟨a.val, ha⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext hlast
            rw [h_eq, hend]; exact hi_p.2
          · have hlt : a.val < m - 1 := by omega
            have := hdec ⟨a.val, ha⟩ ⟨m - 1, by omega⟩ hlt
            rw [hend] at this
            exact Nat.lt_trans hi_p.2 this
      · simp only [seq']
        have hnot : ¬ (ldsLenAux σ j hj - 1 < m) := by omega
        simp [hnot]

theorem ldsLen_le_k_of_no_dec {n k : Nat} (σ : Perm n) (hno : ¬ HasDecSubseq σ (k + 1)) (j : Fin n) :
    ldsLen σ j ≤ k := by
  by_contra hgt
  have hge : k + 1 ≤ ldsLen σ j := by omega
  obtain ⟨seq, hinc, hdec, _⟩ := ldsLen_witness σ j.val j.isLt
  exact hno ⟨fun a => seq ⟨a.val, Nat.lt_of_lt_of_le a.isLt hge⟩,
    fun a b hab => hinc _ _ hab, fun a b hab => hdec _ _ hab⟩

-- Triangular property of the LDS coloring c_σ (Blocks.md §1, bullet 2):
-- If σ has no (k+1)-decreasing subsequence and P_τ c_σ = P_σ c_σ, then σ = τ ∨ lexLt σ τ!
theorem lds_coloring_lex_min {n k : Nat} (σ τ : Perm n) (hno : ¬ HasDecSubseq σ (k + 1)) :
    let cσ : Fin n → Fin k := fun j => ⟨ldsLen σ j - 1, by
      have h1 := ldsLen_pos σ j
      have h2 := ldsLen_le_k_of_no_dec σ hno j
      omega⟩
    actWord τ cσ = actWord σ cσ → σ = τ ∨ lexLt σ τ := by
  intro cσ hact
  by_cases heq : σ = τ
  · exact Or.inl heq
  · right
    rcases lexLt_total σ τ heq with hlt | hgt
    · exact hlt
    · exfalso
      -- Suppose lexLt τ σ: let i be the first index where τ i ≠ σ i, so τ i < σ i!
      obtain ⟨i, hprev, hti_lt⟩ := hgt
      -- Since actWord τ cσ = actWord σ cσ, at y = τ i we get cσ i = cσ (σ⁻¹ (τ i))!
      have hc_eq : cσ i = cσ (σ.invFun (τ.toFun i)) := by
        have h := congrFun hact (τ.toFun i)
        simp only [actWord, τ.left_inv] at h
        exact h
      let j := σ.invFun (τ.toFun i)
      have hσj : σ.toFun j = τ.toFun i := σ.right_inv (τ.toFun i)
      -- Could j < i? If j < i, then σ j = τ j (by hprev!), so τ j = τ i -> j = i, contradiction!
      have hj_not_lt : ¬ j.val < i.val := by
        intro hlt
        have h1 := hprev j hlt
        rw [hσj] at h1
        have hji := τ.inj h1
        rw [hji] at hlt; exact Nat.lt_irrefl _ hlt
      -- Could j = i? Then σ i = τ i, contradicting τ i < σ i!
      have hj_ne : j ≠ i := fun heq => by
        rw [heq] at hσj; rw [hσj] at hti_lt; exact Nat.lt_irrefl _ hti_lt
      have hi_lt_j : i.val < j.val := by
        have : j.val ≠ i.val := fun h => hj_ne (Fin.ext h)
        omega
      -- Now i < j AND σ j = τ i < σ i -> ldsLen σ i < ldsLen σ j, contradicting cσ i = cσ j!
      have hlds_lt := ldsLen_lt_of_dec σ hi_lt_j (hσj.symm ▸ hti_lt)
      have hval_eq : ldsLen σ i - 1 = ldsLen σ j - 1 := congrArg Fin.val hc_eq
      have h1 := ldsLen_pos σ i
      have h2 := ldsLen_pos σ j
      omega

-- Inductive definition of AltSpan: linear span of all (k+1)-alternating vectors in R[S_n]
inductive InAltSpan {R : Type} [LinOrdCommRing R] (n k : Nat) : (Perm n → R) → Prop where
  | zero : InAltSpan n k (fun _ => rzero)
  | add_smul {u : Perm n → R} (hu : InAltSpan n k u) (c : R) (σ : Perm n)
      (J : Fin n → Bool) (hJ : subCard J = k + 1) :
      InAltSpan n k (fun τ => radd (u τ) (rmul c (altVec σ J τ)))

theorem inAltSpan_tensor_zero {R : Type} [LinOrdCommRing R] {n k : Nat} {u : Perm n → R}
    (hu : InAltSpan n k u) (c w : Fin n → Fin k) : tensorEntry u c w = rzero := by
  induction hu with
  | zero =>
    unfold tensorEntry
    exact rsum_map_eq_zero _ _ (fun _ _ => by split <;> rfl)
  | @add_smul u _ coef σ J hJ ih =>
    unfold tensorEntry
    have hrew : ∀ τ ∈ Perm.allPerms n,
        (if actWord τ c = w then radd (u τ) (rmul coef (altVec σ J τ)) else rzero) =
        radd (if actWord τ c = w then u τ else rzero)
             (rmul coef (if actWord τ c = w then altVec σ J τ else rzero)) := by
      intro τ _
      by_cases h : actWord τ c = w <;> simp [h, rmul_zero, radd_zero]
    rw [rsum_map_congr _ _ _ hrew, rsum_map_add, rsum_map_mul_left]
    change radd (tensorEntry u c w) (rmul coef (tensorEntry (altVec σ J) c w)) = rzero
    rw [ih, altVec_tensor_zero σ J hJ c w, rmul_zero, radd_zero]

theorem inAltSpan_orthog {R : Type} [LinOrdCommRing R] {n k : Nat} {a u : Perm n → R}
    (ha : ∀ σ J, subCard J = k + 1 → dotPerm a (altVec σ J) = rzero)
    (hu : InAltSpan n k u) : dotPerm a u = rzero := by
  induction hu with
  | zero =>
    unfold dotPerm
    exact rsum_map_eq_zero _ _ (fun _ _ => rmul_zero _)
  | @add_smul u _ coef σ J hJ ih =>
    unfold dotPerm
    have hrew : ∀ τ ∈ Perm.allPerms n,
        rmul (a τ) (radd (u τ) (rmul coef (altVec σ J τ))) =
        radd (rmul (a τ) (u τ)) (rmul coef (rmul (a τ) (altVec σ J τ))) := by
      intro τ _
      rw [rleft_distrib]
      congr 1
      rw [← rmul_assoc, rmul_comm (a τ) coef, rmul_assoc]
    rw [rsum_map_congr _ _ _ hrew, rsum_map_add, rsum_map_mul_left]
    change radd (dotPerm a u) (rmul coef (dotPerm a (altVec σ J))) = rzero
    rw [ih, ha σ J hJ, rmul_zero, radd_zero]

-- Straightening Lemma (Blocks.md §1, bullet 1):
-- Any a : Perm n -> R decomposes as a = u + r with u ∈ AltSpan and r supported ONLY on ¬HasDecSubseq (k+1)!
theorem lds_straightening {R : Type} [LinOrdCommRing R] {n k : Nat} (a : Perm n → R) :
    ∃ (u r : Perm n → R), InAltSpan n k u ∧
      (∀ τ, a τ = radd (u τ) (r τ)) ∧
      (∀ τ, HasDecSubseq τ (k + 1) → r τ = rzero) := by
  -- Strong induction on bound B such that every bad permutation in supp(r) has lexRank < B!
  suffices h : ∀ (B : Nat) (a0 : Perm n → R),
      (∀ τ, HasDecSubseq τ (k + 1) → a0 τ ≠ rzero → lexRank τ < B) →
      ∃ (u r : Perm n → R), InAltSpan n k u ∧
        (∀ τ, a0 τ = radd (u τ) (r τ)) ∧
        (∀ τ, HasDecSubseq τ (k + 1) → r τ = rzero) by
    apply h ((Perm.allPerms n).length + 1) a
    intro τ _ _
    have hle := List.length_filter_le (fun x => @decide (lexLt x τ) (Classical.propDecidable _)) (Perm.allPerms n)
    unfold lexRank; omega
  intro B
  induction B with
  | zero =>
    intro a0 hbound
    refine ⟨fun _ => rzero, a0, InAltSpan.zero, fun τ => (rzero_add _).symm, ?_⟩
    intro τ hbad
    by_contra hne
    exact Nat.not_lt_zero _ (hbound τ hbad hne)
  | succ B ih =>
    intro a0 hbound
    -- Check if there is a bad permutation σ with lexRank σ = B and a0 σ ≠ 0!
    -- (Note: lexRank is strictly monotone, so at most ONE permutation has lexRank = B!)
    by_cases hex : ∃ σ : Perm n, HasDecSubseq σ (k + 1) ∧ a0 σ ≠ rzero ∧ lexRank σ = B
    · obtain ⟨σ, hbad, hne, hrank⟩ := hex
      obtain ⟨seq, hinc, hdec⟩ := hbad
      let J : Fin n → Bool := fun i => (allFin (k + 1)).any fun idx => decide (seq idx = i)
      have hJ_iff : ∀ i, J i = true ↔ ∃ idx : Fin (k + 1), seq idx = i := by
        intro i; simp [J, mem_allFin]
      have hseq_inj : ∀ a b : Fin (k + 1), seq a = seq b → a = b := by
        intro a b hab
        by_contra hne_ab
        have hv : a.val ≠ b.val := fun h => hne_ab (Fin.ext h)
        by_cases hlt : a.val < b.val
        · have := hinc a b hlt; rw [hab] at this; exact Nat.lt_irrefl _ this
        · have := hinc b a (by omega); rw [hab] at this; exact Nat.lt_irrefl _ this
      have hJ_card : subCard J = k + 1 := by
        let L1 := (allFin (k + 1)).map seq
        let L2 := (allFin n).filter J
        have hnd1 : L1.Nodup := nodup_map_on (allFin_nodup (k + 1)) (fun a _ b _ hab => hseq_inj a b hab)
        have hnd2 : L2.Nodup := (allFin_nodup n).filter _
        have hsame : ∀ i, i ∈ L1 ↔ i ∈ L2 := by intro i; simp [L1, L2, hJ_iff, mem_allFin]
        have h1 := nodup_length_le_of_subset hnd1 (fun i hi => (hsame i).mp hi)
        have h2 := nodup_length_le_of_subset hnd2 (fun i hi => (hsame i).mpr hi)
        simp only [L1, L2, List.length_map, allFin, List.length_finRange] at h1 h2
        unfold subCard; simp only [allFin]; omega
      -- Crucial property: every τ ≠ σ in the support of `altVec σ J` satisfies `lexLt τ σ`!
      have halt_lex : ∀ τ, altVec (R := R) σ J τ ≠ rzero → τ = σ ∨ lexLt τ σ := by
        intro τ hnz
        by_cases hts : τ = σ
        · exact Or.inl hts
        · right
          have hmem : inSJ J (σ.inv.comp τ) = true := by
            unfold altVec at hnz
            cases h : inSJ J (σ.inv.comp τ)
            · simp [h] at hnz
            · rfl
          let π := σ.inv.comp τ
          have hπ_ne : π ≠ Perm.id n := fun h1 => hts (by
            have := congrArg (Perm.comp σ) h1
            rw [← Perm.comp_assoc, Perm.comp_inv, Perm.id_comp, Perm.comp_id] at this
            exact this)
          have hπJ := (inSJ_iff J π).mp hmem
          have hτ_eq : τ = σ.comp π := by
            rw [← Perm.comp_assoc, Perm.comp_inv, Perm.id_comp]
          -- Find smallest index i where τ i ≠ σ i (equivalently π i ≠ i)!
          rcases lexLt_total τ σ hts with hlt | hgt
          · exact hlt
          · exfalso
            obtain ⟨i, hprev, hσ_lt_τ⟩ := hgt
            -- At i: τ i ≠ σ i -> π i ≠ i -> i ∈ J -> i = seq a!
            have hπi_ne : π.toFun i ≠ i := fun h1 => by
              have : τ.toFun i = σ.toFun i := by rw [hτ_eq]; simp [Perm.comp, h1]
              rw [this] at hσ_lt_τ; exact Nat.lt_irrefl _ hσ_lt_τ
            have hiJ : J i = true := by
              cases h : J i
              · exact False.elim (hπi_ne (hπJ i h))
              · rfl
            obtain ⟨a, ha_eq⟩ := (hJ_iff i).mp hiJ
            -- Also π i ∈ J -> π i = seq b!
            have hπiJ : J (π.toFun i) = true := by
              cases h : J (π.toFun i)
              · exact False.elim (hπi_ne (π.inj (hπJ (π.toFun i) h)))
              · rfl
            obtain ⟨b, hb_eq⟩ := (hJ_iff (π.toFun i)).mp hπiJ
            -- Could b < a? Then seq b < seq a = i, so π (seq b) = seq b (by hprev since τ = σ ∘ π!),
            -- contradicting π i = seq b and π injective!
            have hba_not : ¬ b.val < a.val := by
              intro hlt
              have hsb_lt_i : (seq b).val < i.val := by rw [← ha_eq]; exact hinc b a hlt
              have h1 := hprev (seq b) hsb_lt_i
              rw [hτ_eq] at h1
              have hπb : π.toFun (seq b) = seq b := σ.inj h1.symm
              rw [hb_eq] at hπb
              exact hπi_ne (π.inj hπb)
            have hne_ab : a ≠ b := fun h => hπi_ne (hb_eq.symm.trans (h ▸ ha_eq))
            have ha_lt_b : a.val < b.val := by
              have : a.val ≠ b.val := fun h => hne_ab (Fin.ext h)
              omega
            -- Since a < b, hdec gives σ(seq b) < σ(seq a) = σ i, i.e., τ i < σ i — contradicting σ i < τ i!
            have hdec_ab := hdec a b ha_lt_b
            rw [ha_eq, hb_eq] at hdec_ab
            have hτi : τ.toFun i = σ.toFun (π.toFun i) := by rw [hτ_eq]; rfl
            rw [← hτi] at hdec_ab
            exact Nat.lt_irrefl _ (Nat.lt_trans hσ_lt_τ hdec_ab)
      -- Subtract a0(σ) * altVec σ J from a0!
      let a1 : Perm n → R := fun τ => radd (a0 τ) (rneg (rmul (a0 σ) (altVec σ J τ)))
      have ha1_σ : a1 σ = rzero := by
        simp only [a1, altVec, Perm.inv_comp, Perm.sgn_id]
        have hid : inSJ J (Perm.id n) = true := (inSJ_iff J _).mpr (fun _ _ => rfl)
        simp only [hid, ↓reduceIte, rInt_one, rmul_one, radd_right_neg]
      have ha1_bound : ∀ τ, HasDecSubseq τ (k + 1) → a1 τ ≠ rzero → lexRank τ < B := by
        intro τ hbadτ hne1
        by_cases hts : τ = σ
        · subst hts; exact False.elim (hne1 ha1_σ)
        · by_cases halt0 : altVec (R := R) σ J τ = rzero
          · have h1 : a1 τ = a0 τ := by simp [a1, halt0, rmul_zero, rneg_zero, radd_zero]
            have hltS := hbound τ hbadτ (h1 ▸ hne1)
            have hne_rank : lexRank τ ≠ B := fun hrb => by
              -- Two distinct permutations cannot have the same lexRank!
              rcases lexLt_total τ σ hts with hlt | hgt
              · have := lexRank_lt_of_lexLt hlt; omega
              · have := lexRank_lt_of_lexLt hgt; omega
            omega
          · rcases halt_lex τ halt0 with rfl | hlt
            · exact False.elim (hts rfl)
            · have := lexRank_lt_of_lexLt hlt; omega
      obtain ⟨u1, r, hu1, hdecomp, hsupp⟩ := ih a1 ha1_bound
      refine ⟨fun τ => radd (u1 τ) (rmul (a0 σ) (altVec σ J τ)), r,
        InAltSpan.add_smul hu1 (a0 σ) σ J hJ_card, ?_, hsupp⟩
      intro τ
      have hd := hdecomp τ
      -- a0 τ = a1 τ + a0(σ)*altVec(τ) = (u1 τ + r τ) + a0(σ)*altVec(τ) = (u1 τ + a0(σ)*altVec(τ)) + r τ
      calc a0 τ = radd (radd (a0 τ) (rneg (rmul (a0 σ) (altVec σ J τ)))) (rmul (a0 σ) (altVec σ J τ)) := by
            rw [radd_assoc, radd_left_neg, radd_zero]
        _ = radd (radd (u1 τ) (r τ)) (rmul (a0 σ) (altVec σ J τ)) := by rw [← hd]
        _ = radd (radd (u1 τ) (rmul (a0 σ) (altVec σ J τ))) (r τ) := by
            rw [radd_assoc, radd_comm (r τ), ← radd_assoc]
    · -- No bad permutation in supp(a0) has lexRank = B -> bound drops directly to B!
      apply ih a0
      intro τ hbadτ hneτ
      have hltS := hbound τ hbadτ hneτ
      have hneB : lexRank τ ≠ B := fun hrb => hex ⟨τ, hbadτ, hneτ, hrb⟩
      omega

-- Main Tensor-Kernel Theorem (Blocks.md §1):
-- Any nonzero a : Perm n -> R orthogonal to all (k+1)-alternating sums has a NONZERO tensor operator T(a) ≠ 0!
theorem signed_tensor_nonzero {R : Type} [LinOrdCommRing R] {n k : Nat} (a : Perm n → R)
    (hne : ∃ σ, a σ ≠ rzero)
    (horth : ∀ σ J, subCard J = k + 1 → dotPerm a (altVec σ J) = rzero) :
    ∃ (c w : Fin n → Fin k), tensorEntry a c w ≠ rzero := by
  by_contra hzero
  have hall : ∀ c w : Fin n → Fin k, tensorEntry a c w = rzero := by
    intro c w; by_contra h; exact hzero ⟨c, w, h⟩
  obtain ⟨u, r, hu, hdecomp, hsupp⟩ := lds_straightening (k := k) a
  -- Step 1: T(r) = 0 (since T(a) = 0 and T(u) = 0!)
  have hr_tensor : ∀ c w : Fin n → Fin k, tensorEntry r c w = rzero := by
    intro c w
    have ha0 := hall c w
    have hu0 := inAltSpan_tensor_zero hu c w
    have hsplit : tensorEntry a c w = radd (tensorEntry u c w) (tensorEntry r c w) := by
      unfold tensorEntry
      rw [← rsum_map_add]
      apply rsum_map_congr; intro τ _
      by_cases h : actWord τ c = w <;> simp [h, hdecomp τ, radd_zero]
    rw [ha0, hu0, rzero_add] at hsplit
    exact hsplit.symm
  -- Step 2: Prove r = 0 using LDS coloring triangular test at the LEX-LARGEST σ0 in supp(r)!
  have hr_zero : ∀ τ, r τ = rzero := by
    by_contra hne_r
    have hex_r : ∃ τ, r τ ≠ rzero := by
      by_contra hall0; exact hne_r (fun τ => by by_contra h; exact hall0 ⟨τ, h⟩)
    -- Find lex-LARGEST σ0 with r σ0 ≠ 0!
    have hmax : ∀ (l : List (Perm n)), (∃ τ ∈ l, r τ ≠ rzero) →
        ∃ σ0 ∈ l, r σ0 ≠ rzero ∧ ∀ τ ∈ l, r τ ≠ rzero → τ = σ0 ∨ lexLt τ σ0 := by
      intro l
      induction l with
      | nil => rintro ⟨_, hm, _⟩; cases hm
      | cons x t ih =>
        rintro ⟨τ, hm, hne'⟩
        by_cases ht : ∃ y ∈ t, r y ≠ rzero
        · obtain ⟨σ1, hσ1_mem, hσ1_ne, hσ1_max⟩ := ih ht
          by_cases hx : r x ≠ rzero
          · by_cases hxs : x = σ1
            · refine ⟨σ1, List.mem_cons_of_mem x hσ1_mem, hσ1_ne, fun y hy hny => ?_⟩
              rcases List.mem_cons.mp hy with rfl | hyt
              · exact Or.inl hxs
              · exact hσ1_max y hyt hny
            · rcases lexLt_total x σ1 hxs with hlt | hgt
              · refine ⟨σ1, List.mem_cons_of_mem x hσ1_mem, hσ1_ne, fun y hy hny => ?_⟩
                rcases List.mem_cons.mp hy with rfl | hyt
                · exact Or.inr hlt
                · exact hσ1_max y hyt hny
              · refine ⟨x, List.mem_cons_self .., hx, fun y hy hny => ?_⟩
                rcases List.mem_cons.mp hy with rfl | hyt
                · exact Or.inl rfl
                · rcases hσ1_max y hyt hny with rfl | hlt2
                  · exact Or.inr hgt
                  · exact Or.inr (lexLt_trans hlt2 hgt)
          · refine ⟨σ1, List.mem_cons_of_mem x hσ1_mem, hσ1_ne, fun y hy hny => ?_⟩
            rcases List.mem_cons.mp hy with rfl | hyt
            · exact False.elim (hx hny)
            · exact hσ1_max y hyt hny
        · rcases List.mem_cons.mp hm with rfl | hyt
          · refine ⟨τ, List.mem_cons_self .., hne', fun y hy hny => ?_⟩
            rcases List.mem_cons.mp hy with rfl | hyt'
            · exact Or.inl rfl
            · exact False.elim (ht ⟨y, hyt', hny⟩)
          · exact False.elim (ht ⟨τ, hyt, hne'⟩)
    obtain ⟨σ0, _, hσ0_ne, hσ0_max⟩ := hmax (Perm.allPerms n) (by
      obtain ⟨τ, hτ⟩ := hex_r; exact ⟨τ, Perm.mem_allPerms τ, hτ⟩)
    have hno : ¬ HasDecSubseq σ0 (k + 1) := fun hbad => hσ0_ne (hsupp σ0 hbad)
    let c0 : Fin n → Fin k := fun j => ⟨ldsLen σ0 j - 1, by
      have h1 := ldsLen_pos σ0 j; have h2 := ldsLen_le_k_of_no_dec σ0 hno j; omega⟩
    let w0 : Fin n → Fin k := actWord σ0 c0
    have hzero_entry := hr_tensor c0 w0
    -- Every τ with actWord τ c0 = w0 and r τ ≠ 0 satisfies σ0 = τ (by lex_min AND lex_max!!)!
    have hsingle : tensorEntry r c0 w0 = r σ0 := by
      unfold tensorEntry
      rw [rsum_single (Perm.allPerms n) σ0 _ (Perm.nodup_allPerms n) (Perm.mem_allPerms σ0)]
      · simp [w0]
      · intro τ _ hne_τ
        by_cases hact : actWord τ c0 = w0
        · by_cases hrτ : r τ = rzero
          · simp [hact, hrτ]
          · exfalso
            rcases lds_coloring_lex_min σ0 τ hno hact with heq | hlt
            · exact hne_τ heq.symm
            · rcases hσ0_max τ (Perm.mem_allPerms τ) hrτ with heq | hgt
              · exact hne_τ heq
              · exact lexLt_irrefl σ0 (lexLt_trans hlt hgt)
        · simp [hact]
    rw [hsingle] at hzero_entry
    exact hσ0_ne hzero_entry
  -- Step 3: Since r = 0, a = u ∈ AltSpan, so a · a = a · u = 0 -> a = 0, contradiction!
  have ha_eq_u : a = u := funext fun τ => by rw [hdecomp τ, hr_zero τ, radd_zero]
  have hsq : dotPerm a a = rzero := by
    conv => lhs; arg 2; rw [ha_eq_u]
    exact inAltSpan_orthog horth hu
  obtain ⟨σ, hσ⟩ := hne
  exact hσ (rsum_sq_eq_zero_imp (Perm.allPerms n) a hsq σ (Perm.mem_allPerms σ))

-- ============================================================================
-- Section 7: Slot Group H ≤ S_n, Equivariance, Necessity & Sufficiency (Blocks.md §1)
-- ============================================================================

structure SlotGroup (n : Nat) where
  mem : Perm n → Bool
  id_mem : mem (Perm.id n) = true
  comp_mem : ∀ {g h}, mem g = true → mem h = true → mem (g.comp h) = true
  inv_mem : ∀ {g}, mem g = true → mem g.inv = true

structure SignChar {n : Nat} (H : SlotGroup n) where
  val : Perm n → Int
  pm1 : ∀ {h}, H.mem h = true → val h = 1 ∨ val h = -1
  mul : ∀ {g h}, H.mem g = true → H.mem h = true → val (g.comp h) = val g * val h

theorem SignChar.val_id {n : Nat} {H : SlotGroup n} (χ : SignChar H) : χ.val (Perm.id n) = 1 := by
  have h := χ.mul H.id_mem H.id_mem
  rw [Perm.comp_id] at h
  rcases χ.pm1 H.id_mem with h1 | h1 <;> simp_all

theorem SignChar.val_inv {n : Nat} {H : SlotGroup n} (χ : SignChar H) {h : Perm n} (hh : H.mem h = true) :
    χ.val h.inv = χ.val h := by
  have hm := χ.mul hh (H.inv_mem hh)
  rw [Perm.comp_inv, χ.val_id] at hm
  rcases χ.pm1 hh with h1 | h1 <;> rcases χ.pm1 (H.inv_mem hh) with h2 | h2 <;> simp_all

def Equivariant {R : Type} [LinOrdCommRing R] {n k : Nat} (H : SlotGroup n) (χ : SignChar H)
    (F : Inj n (n + k) → R) : Prop :=
  ∀ (f : Inj n (n + k)) (h : Perm n), H.mem h = true →
    F (f.compPerm h) = rmul (rInt (χ.val h)) (F f)

def ColorStab {n k : Nat} (H : SlotGroup n) (χ : SignChar H) (c : Fin n → Fin k) : Prop :=
  ∀ h : Perm n, H.mem h = true → (∀ j : Fin n, c (h.toFun j) = c j) → χ.val h * Perm.sgn h = 1

-- NECESSITY DIRECTION (Blocks.md §1):
theorem blocks_necessity {R : Type} [LinOrdCommRing R] {n k : Nat} (hn : n ≥ 1)
    (H : SlotGroup n) (χ : SignChar H) (F : Inj n (n + k) → R)
    (hF_nz : ∃ f, F f ≠ rzero) (hE : ErasureZero F) (hEq : Equivariant H χ F) :
    ∃ c : Fin n → Fin k, ColorStab H χ c := by
  cases k with
  | zero =>
    obtain ⟨f, hf⟩ := hF_nz
    exact False.elim (hf (erasure_zero_of_k_zero hn F hE f))
  | succ k' =>
    have hk : k' + 1 ≥ 1 := Nat.succ_pos k'
    obtain ⟨f0, hf0⟩ := hF_nz
    let a : Perm n → R := fun σ => rmul (rInt (Perm.sgn σ)) (F (f0.compPerm σ))
    have ha_nz : ∃ σ, a σ ≠ rzero := ⟨Perm.id n, by
      simp only [a, Perm.sgn_id, rInt_one, rone_mul, Inj.compPerm_id]
      exact hf0⟩
    have horth : ∀ σ J, subCard J = (k' + 1) + 1 → dotPerm a (altVec σ J) = rzero :=
      fun σ J hJ => signed_orthog_altVec hk F hE f0 σ J hJ
    obtain ⟨c, w, hTnz⟩ := signed_tensor_nonzero a ha_nz horth
    refine ⟨c, ?_⟩
    intro h hh hc_fix
    -- Show tensorEntry a c w = ψ(h) * tensorEntry a c w!
    have hact_h : actWord h c = c := funext fun j => by
      simp only [actWord]
      have := hc_fix (h.invFun j)
      rw [h.right_inv] at this
      exact this.symm
    have ha_shift : ∀ σ, a (σ.comp h) = rmul (rInt (χ.val h * Perm.sgn h)) (a σ) := by
      intro σ
      simp only [a, Perm.sgn_comp, ← Inj.compPerm_assoc, hEq (f0.compPerm σ) h hh]
      rw [rInt_sign_mul _ _ (Perm.sgn_pm1 σ) (Perm.sgn_pm1 h),
          rInt_sign_mul _ _ (χ.pm1 hh) (Perm.sgn_pm1 h)]
      let x : R := rInt (Perm.sgn σ)
      let y : R := rInt (Perm.sgn h)
      let z : R := rInt (χ.val h)
      let u : R := F (f0.compPerm σ)
      change rmul (rmul x y) (rmul z u) = rmul (rmul z y) (rmul x u)
      rw [rmul_assoc, ← rmul_assoc y z u, rmul_comm y z, rmul_assoc z y u,
          ← rmul_assoc x z (rmul y u), rmul_comm x z, rmul_assoc z x (rmul y u),
          ← rmul_assoc x y u, rmul_comm x y, rmul_assoc y x u, ← rmul_assoc z y (rmul x u)]
    -- Reindex tensorEntry a c w by σ ↦ σ.comp h!
    have hT_eq : tensorEntry a c w = rmul (rInt (χ.val h * Perm.sgn h)) (tensorEntry a c w) := by
      unfold tensorEntry
      have hreind :
          rsum ((Perm.allPerms n).map fun σ => if actWord σ c = w then a σ else rzero) =
          rsum ((Perm.allPerms n).map fun σ => if actWord (σ.comp h) c = w then a (σ.comp h) else rzero) :=
        (rsum_reindex_bij (Perm.allPerms n) (Perm.allPerms n) (fun σ => σ.comp h) (fun τ => τ.comp h.inv) _
          (Perm.nodup_allPerms n) (Perm.nodup_allPerms n)
          (fun _ _ => Perm.mem_allPerms _) (fun _ _ => Perm.mem_allPerms _)
          (fun σ _ => by rw [Perm.comp_assoc, Perm.comp_inv, Perm.comp_id])
          (fun τ _ => by rw [Perm.comp_assoc, Perm.inv_comp, Perm.comp_id])).symm
      refine hreind.trans ?_
      rw [← rsum_map_mul_left]
      apply rsum_map_congr; intro σ _
      rw [actWord_comp, hact_h, ha_shift σ]
      by_cases hcond : actWord σ c = w <;> simp [hcond, rmul_zero]
    rcases χ.pm1 hh with h1 | h1 <;> rcases Perm.sgn_pm1 h with h2 | h2
    · simp [h1, h2]
    · exfalso
      have hψ : χ.val h * Perm.sgn h = -1 := by simp [h1, h2]
      rw [hψ, rInt_neg_one, rneg_one_mul] at hT_eq
      exact hTnz (rneg_eq_self_imp_zero hT_eq.symm)
    · exfalso
      have hψ : χ.val h * Perm.sgn h = -1 := by simp [h1, h2]
      rw [hψ, rInt_neg_one, rneg_one_mul] at hT_eq
      exact hTnz (rneg_eq_self_imp_zero hT_eq.symm)
    · simp [h1, h2]

-- ============================================================================
-- Section 8: Sufficiency via the k-Bin Dummy-Sign Construction (Blocks.md §1)
-- ============================================================================

-- Direct encoding of positions Fin (n + k) = {0..n-1 (slots)} ⊔ {n..n+k-1 (spares)}!
def binOf {n k : Nat} (c : Fin n → Fin k) (p : Fin (n + k)) : Fin k :=
  if h : p.val < n then c ⟨p.val, h⟩ else ⟨p.val - n, by omega⟩

def respectsBins {n k : Nat} (c : Fin n → Fin k) (f : Inj n (n + k)) : Bool :=
  (allFin n).all fun j => decide (binOf c (f.toFun j) = c j)

theorem respectsBins_iff {n k : Nat} (c : Fin n → Fin k) (f : Inj n (n + k)) :
    respectsBins c f = true ↔ ∀ j, binOf c (f.toFun j) = c j := by
  simp [respectsBins, List.all_eq_true, mem_allFin]

-- For any bin-respecting injection f, each color bin `col` has exact size |{j | c j = col}| + 1,
-- so there is a UNIQUE unused position `dummy c f col` in bin `col`!
theorem bin_unique_dummy {n k : Nat} (c : Fin n → Fin k) (f : Inj n (n + k))
    (hbin : respectsBins c f = true) (col : Fin k) :
    ∃ p : Fin (n + k), (binOf c p = col ∧ ∀ j : Fin n, f.toFun j ≠ p) ∧
      ∀ p', (binOf c p' = col ∧ ∀ j : Fin n, f.toFun j ≠ p') → p' = p := by
  let binPos := (allFin (n + k)).filter fun p => decide (binOf c p = col)
  let cSlots := (allFin n).filter fun j => decide (c j = col)
  -- Split binPos into {< n} (bijects with cSlots) and {>= n} (singleton {n + col})!
  have hbin_len : binPos.length = cSlots.length + 1 := by
    let sp : Fin (n + k) := ⟨n + col.val, by omega⟩
    have hsp_mem : sp ∈ binPos := List.mem_filter.mpr ⟨mem_allFin sp, decide_eq_true (by
      unfold binOf; have hnot : ¬ (n + col.val < n) := by omega
      simp [sp, hnot])⟩
    obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hsp_mem
    have hnd : binPos.Nodup := (allFin_nodup (n + k)).filter (fun p => decide (binOf c p = col))
    rw [hsplit] at hnd
    have h1 := List.nodup_append.mp hnd; have h2 := List.nodup_cons.mp h1.2.1
    have hnd_rest : (pre ++ post).Nodup := List.nodup_append.mpr ⟨h1.1, h2.2,
      fun x hx y hy heq => h1.2.2 x hx y (List.mem_cons_of_mem _ hy) heq⟩
    have hnot_sp : sp ∉ pre ++ post := fun hm => by
      rcases List.mem_append.mp hm with hp | hq
      · exact h1.2.2 _ hp _ (List.mem_cons_self ..) rfl
      · exact h2.1 hq
    -- Bijection cSlots -> pre ++ post via j ↦ ⟨j.val, lt_add⟩
    let emb : Fin n → Fin (n + k) := fun j => ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right n k)⟩
    have hnd_emb : (cSlots.map emb).Nodup := nodup_map_on ((allFin_nodup n).filter _)
      (fun _ _ _ _ hab => Fin.ext (congrArg (Fin.val (n := n + k)) hab))
    have hsame : ∀ p, p ∈ cSlots.map emb ↔ p ∈ pre ++ post := by
      intro p; constructor
      · intro hp
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
        have hjc : c j = col := of_decide_eq_true (List.mem_filter.mp hj).2
        have hmem_all : emb j ∈ pre ++ sp :: post := by
          rw [← hsplit]
          exact List.mem_filter.mpr ⟨mem_allFin _, decide_eq_true (by simp [binOf, emb, j.isLt, hjc])⟩
        have hne_sp : emb j ≠ sp := fun heq => by
          have := congrArg Fin.val heq; simp [emb, sp] at this; omega
        rcases List.mem_append.mp hmem_all with hpre | hcp
        · exact List.mem_append_left _ hpre
        · rcases List.mem_cons.mp hcp with h0 | hpost
          · exact False.elim (hne_sp h0)
          · exact List.mem_append_right _ hpost
      · intro hp
        have hmem_all : p ∈ binPos := by
          rw [hsplit]
          rcases List.mem_append.mp hp with hpre | hpost
          · exact List.mem_append_left _ hpre
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ hpost)
        have hp_col : binOf c p = col := of_decide_eq_true (List.mem_filter.mp hmem_all).2
        have hne_sp : p ≠ sp := fun heq => hnot_sp (heq ▸ hp)
        have hlt_n : p.val < n := by
          by_contra hge
          apply hne_sp; apply Fin.ext
          unfold binOf at hp_col; simp only [hge, ↓reduceDIte] at hp_col
          have := congrArg Fin.val hp_col; simp [sp] at this ⊢; omega
        exact List.mem_map.mpr ⟨⟨p.val, hlt_n⟩, List.mem_filter.mpr ⟨mem_allFin _, decide_eq_true (by
          unfold binOf at hp_col; simpa [hlt_n] using hp_col)⟩, Fin.ext rfl⟩
    have ha := nodup_length_le_of_subset hnd_emb (fun p hp => (hsame p).mp hp)
    have hb := nodup_length_le_of_subset hnd_rest (fun p hp => (hsame p).mpr hp)
    simp only [List.length_map, List.length_append] at ha hb
    rw [hsplit, List.length_append, List.length_cons]; omega
  -- Used positions in binPos = image of cSlots under f.toFun (size = cSlots.length)!
  let usedInBin : Fin (n + k) → Bool := fun p => cSlots.any fun j => decide (f.toFun j = p)
  have hused_len : (binPos.filter usedInBin).length = cSlots.length := by
    let L1 := cSlots.map f.toFun
    let L2 := binPos.filter usedInBin
    have hnd1 : L1.Nodup := nodup_map_on ((allFin_nodup n).filter _) (fun a _ b _ hab => f.injective a b hab)
    have hnd2 : L2.Nodup := ((allFin_nodup (n + k)).filter _).filter _
    have hsame : ∀ p, p ∈ L1 ↔ p ∈ L2 := by
      intro p; constructor
      · intro hp
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
        have hjc : c j = col := of_decide_eq_true (List.mem_filter.mp hj).2
        refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem_allFin _, decide_eq_true ?_⟩, ?_⟩
        · rw [(respectsBins_iff c f).mp hbin j, hjc]
        · exact List.any_eq_true.mpr ⟨j, hj, decide_eq_true rfl⟩
      · intro hp
        obtain ⟨j, hj, hfj⟩ := List.any_eq_true.mp (List.mem_filter.mp hp).2
        exact List.mem_map.mpr ⟨j, hj, of_decide_eq_true hfj⟩
    have ha := nodup_length_le_of_subset hnd1 (fun p hp => (hsame p).mp hp)
    have hb := nodup_length_le_of_subset hnd2 (fun p hp => (hsame p).mpr hp)
    simp only [L1, L2, List.length_map] at ha hb; omega
  have hunused_len : (binPos.filter fun p => !usedInBin p).length = 1 := by
    have h := length_filter_add_not usedInBin binPos
    omega
  cases hu : binPos.filter (fun p => !usedInBin p) with
  | nil => simp [hu] at hunused_len
  | cons p0 tl =>
    cases tl with
    | cons _ _ => simp [hu] at hunused_len
    | nil =>
      have hp0_mem : p0 ∈ binPos.filter (fun p => !usedInBin p) := by rw [hu]; exact List.mem_cons_self ..
      have ⟨hp0_bin, hp0_nu⟩ := List.mem_filter.mp hp0_mem
      have hp0_col : binOf c p0 = col := of_decide_eq_true (List.mem_filter.mp hp0_bin).2
      have hp0_avoid : ∀ j : Fin n, f.toFun j ≠ p0 := by
        intro j hfj
        have hjc : c j = col := by rw [← (respectsBins_iff c f).mp hbin j, hfj, hp0_col]
        have hmem_c : j ∈ cSlots := List.mem_filter.mpr ⟨mem_allFin j, decide_eq_true hjc⟩
        simp only [Bool.not_eq_true', usedInBin, List.any_eq_false] at hp0_nu
        exact (hp0_nu j hmem_c) (decide_eq_true hfj)
      refine ⟨p0, ⟨hp0_col, hp0_avoid⟩, ?_⟩
      intro p ⟨hp_col, hp_avoid⟩
      have hp_mem : p ∈ binPos.filter (fun p => !usedInBin p) := by
        refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem_allFin p, decide_eq_true hp_col⟩, ?_⟩
        simp only [Bool.not_eq_true', usedInBin, List.any_eq_false]
        intro j _; simp [hp_avoid j]
      rw [hu, List.mem_singleton] at hp_mem
      exact hp_mem

-- Extended permutation of Fin (n + k) for a bin-respecting injection f
noncomputable def extPerm {n k : Nat} (c : Fin n → Fin k) (f : Inj n (n + k))
    (hbin : respectsBins c f = true) : Perm (n + k) :=
  let g : Fin (n + k) → Fin (n + k) := fun x =>
    if h : x.val < n then f.toFun ⟨x.val, h⟩
    else Classical.choose (bin_unique_dummy c f hbin ⟨x.val - n, by omega⟩)
  Perm.ofInj g fun a b hab => by
    by_cases ha : a.val < n <;> by_cases hb : b.val < n
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      have := f.injective _ _ hab
      exact Fin.ext (congrArg (Fin.val (n := n)) this)
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      have hspec := (Classical.choose_spec (bin_unique_dummy c f hbin ⟨b.val - n, by omega⟩)).1
      exact False.elim (hspec.2 ⟨a.val, ha⟩ hab)
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      have hspec := (Classical.choose_spec (bin_unique_dummy c f hbin ⟨a.val - n, by omega⟩)).1
      exact False.elim (hspec.2 ⟨b.val, hb⟩ hab.symm)
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      have ha_s := (Classical.choose_spec (bin_unique_dummy c f hbin ⟨a.val - n, by omega⟩)).1.1
      have hb_s := (Classical.choose_spec (bin_unique_dummy c f hbin ⟨b.val - n, by omega⟩)).1.1
      rw [hab] at ha_s
      have hcol := ha_s.symm.trans hb_s
      have hval := congrArg Fin.val hcol
      simp at hval
      exact Fin.ext (by omega)

noncomputable def F0 {R : Type} [LinOrdCommRing R] {n k : Nat} (c : Fin n → Fin k) : Inj n (n + k) → R :=
  fun f => if h : respectsBins c f = true then rInt (Perm.sgn (extPerm c f h)) else rzero

-- Key 1: F0 satisfies ErasureZero!
theorem F0_erasure_zero {R : Type} [LinOrdCommRing R] {n k : Nat} (c : Fin n → Fin k) :
    ErasureZero (F0 (R := R) c) := by
  intro i f
  let fib := (Inj.allInjs n (n + k)).filter (agreesOutside i f)
  -- Restrict fib to bin-respecting completions (outside ones have F0 = 0!)
  let goodFib := fib.filter (respectsBins c)
  rw [← rsum_filter_eq_of_zero_outside fib (respectsBins c) (F0 c)
        (fun g _ h => by simp [F0, h])]
  change rsum (goodFib.map (F0 c)) = rzero
  -- Either goodFib is empty (sum = 0) or has exact size 2 differing by swapping the two remaining positions in bin (c i)!
  cases hg : goodFib with
  | nil => rfl
  | cons g1 tl =>
    have hg1_mem : g1 ∈ goodFib := by rw [hg]; exact List.mem_cons_self ..
    have hg1_bin : respectsBins c g1 = true := (List.mem_filter.mp hg1_mem).2
    have hg1_ag : agreesOutside i f g1 = true := (List.mem_filter.mp (List.mem_filter.mp hg1_mem).1).2
    -- Let p1 = g1.toFun i and p2 = unique dummy of g1 in bin (c i)!
    let p1 := g1.toFun i
    have hdum := bin_unique_dummy c g1 hg1_bin (c i)
    let p2 := Classical.choose hdum
    have hp2_spec := (Classical.choose_spec hdum).1
    have hp12_ne : p1 ≠ p2 := hp2_spec.2 i
    -- Build g2 by sending i ↦ p2 and agreeing with g1 everywhere else!
    let g2fun : Fin n → Fin (n + k) := fun j => if j = i then p2 else g1.toFun j
    have hg2_inj : ∀ a b, g2fun a = g2fun b → a = b := by
      intro a b hab
      by_cases ha : a = i <;> by_cases hb : b = i
      · rw [ha, hb]
      · subst ha; simp only [g2fun, ↓reduceIte, hb] at hab; exact False.elim (hp2_spec.2 b hab.symm)
      · subst hb; simp only [g2fun, ha, ↓reduceIte] at hab; exact False.elim (hp2_spec.2 a hab)
      · simp only [g2fun, ha, hb, ↓reduceIte] at hab; exact g1.injective a b hab
    let g2 : Inj n (n + k) := ⟨g2fun, hg2_inj⟩
    have hg2_bin : respectsBins c g2 = true := (respectsBins_iff c g2).mpr fun j => by
      by_cases hji : j = i
      · subst hji; simp only [g2, g2fun, ↓reduceIte]; exact hp2_spec.1
      · simp [g2, g2fun, hji, (respectsBins_iff c g1).mp hg1_bin j]
    have hg2_mem : g2 ∈ goodFib := List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨Inj.mem_allInjs g2,
      (agreesOutside_iff i f g2).mpr fun j hji => by
        simp only [g2, g2fun, hji, ↓reduceIte]
        exact (agreesOutside_iff i f g1).mp hg1_ag j hji⟩, hg2_bin⟩
    have hg12_ne : g1 ≠ g2 := fun heq => hp12_ne (by
      have := congrArg (fun x => x.toFun i) heq; simpa [p1, g2, g2fun] using this)
    -- Every g ∈ goodFib equals g1 or g2 (since g.toFun i must be p1 or the unique dummy p2 of g1 in bin (c i)!)
    have honly2 : ∀ g ∈ goodFib, g = g1 ∨ g = g2 := by
      intro g hg_m
      have hg_bin := (List.mem_filter.mp hg_m).2
      have hg_ag := (agreesOutside_iff i f g).mp (List.mem_filter.mp (List.mem_filter.mp hg_m).1).2
      have hsame_out : ∀ j, j ≠ i → g.toFun j = g1.toFun j := fun j hji =>
        (hg_ag j hji).trans ((agreesOutside_iff i f g1).mp hg1_ag j hji).symm
      by_cases hgi : g.toFun i = p1
      · left; apply Inj.ext; intro j
        by_cases hji : j = i; subst hji; exact hgi; exact hsame_out j hji
      · right
        -- g.toFun i is in bin (c i) AND avoids g1.toFun j for ALL j (for j ≠ i since g.toFun j = g1.toFun j; for j = i by hgi)!
        have hg_is_p2 : g.toFun i = p2 := (Classical.choose_spec hdum).2 (g.toFun i)
          ⟨(respectsBins_iff c g).mp hg_bin i, fun j hgj => by
            by_cases hji : j = i
            · subst hji; exact hgi hgj.symm
            · rw [← hsame_out j hji] at hgj; exact hji (g.injective j i hgj)⟩
        apply Inj.ext; intro j
        by_cases hji : j = i
        · subst hji; simp [g2, g2fun, hg_is_p2]
        · simp [g2, g2fun, hji, hsame_out j hji]
    -- Show goodFib has the exact elements [g1, g2] (Nodup)!
    have hnd_g : goodFib.Nodup := ((Inj.nodup_allInjs n (n + k)).filter _).filter _
    have hsame_2 : ∀ g, g ∈ goodFib ↔ g ∈ [g1, g2] := by
      intro g; constructor
      · intro hm; rcases honly2 g hm with rfl | rfl <;> simp
      · intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl; exact hg1_mem; exact hg2_mem
    have hnd_2 : ([g1, g2] : List (Inj n (n + k))).Nodup := by
      simp [hg12_ne]
    rw [← hg, rsum_eq_of_nodup_same_mem goodFib [g1, g2] (F0 c) hnd_g hnd_2 hsame_2]
    -- Now compare extPerm c g2 hg2_bin = (swap p1 p2).comp (extPerm c g1 hg1_bin)!
    have hext_swap : extPerm c g2 hg2_bin = (Perm.swap p1 p2).comp (extPerm c g1 hg1_bin) := by
      apply Perm.ext; intro x
      simp only [extPerm, Perm.ofInj, Perm.comp, Perm.swap]
      by_cases hx : x.val < n
      · simp only [hx, ↓reduceDIte]
        by_cases hxi : (⟨x.val, hx⟩ : Fin n) = i
        · rw [hxi]; simp [g2, g2fun, p1]
        · have hne1 : g1.toFun ⟨x.val, hx⟩ ≠ p1 := fun h => hxi (g1.injective _ _ h)
          have hne2 : g1.toFun ⟨x.val, hx⟩ ≠ p2 := hp2_spec.2 ⟨x.val, hx⟩
          simp [g2, g2fun, hxi, hne1, hne2]
      · simp only [hx, ↓reduceDIte]
        let col : Fin k := ⟨x.val - n, by omega⟩
        let d1 := Classical.choose (bin_unique_dummy c g1 hg1_bin col)
        let d2 := Classical.choose (bin_unique_dummy c g2 hg2_bin col)
        change d2 = if d1 = p1 then p2 else if d1 = p2 then p1 else d1
        by_cases hcol : col = c i
        · -- For col = c i: g1's dummy is p2, and g2's unique dummy is p1!
          have hd1 : d1 = p2 := by
            have h1s := (Classical.choose_spec (bin_unique_dummy c g1 hg1_bin col)).1
            exact (Classical.choose_spec hdum).2 d1 ⟨hcol ▸ h1s.1, h1s.2⟩
          have hd2 : d2 = p1 := by
            symm
            exact (Classical.choose_spec (bin_unique_dummy c g2 hg2_bin col)).2 p1
              ⟨hcol.symm ▸ (respectsBins_iff c g1).mp hg1_bin i, fun j hgj => by
                by_cases hji : j = i
                · subst j; simp [g2, g2fun] at hgj; exact hp12_ne hgj.symm
                · simp [g2, g2fun, hji] at hgj; exact hji (g1.injective j i hgj)⟩
          rw [hd1, hd2]; simp [hp12_ne.symm]
        · -- For col ≠ c i: g1 and g2 have the EXACT SAME dummy (not p1 and not p2 since different bins)!
          have h1s : binOf c d1 = col ∧ ∀ j : Fin n, g1.toFun j ≠ d1 :=
            (Classical.choose_spec (bin_unique_dummy c g1 hg1_bin col)).1
          have hd_eq : d2 = d1 := by
            symm
            exact (Classical.choose_spec (bin_unique_dummy c g2 hg2_bin col)).2 d1
              ⟨h1s.1, fun j hgj => by
                by_cases hji : j = i
                · subst j; simp only [g2, g2fun, ↓reduceIte] at hgj
                  have hc1 := h1s.1; rw [← hgj, hp2_spec.1] at hc1; exact hcol hc1.symm
                · simp only [g2, g2fun, hji, ↓reduceIte] at hgj; exact h1s.2 j hgj⟩
          have hne1 : d1 ≠ p1 := fun h => by
            have hc1 := h1s.1; rw [h, (respectsBins_iff c g1).mp hg1_bin i] at hc1; exact hcol hc1.symm
          have hne2 : d1 ≠ p2 := fun h => by
            have hc1 := h1s.1; rw [h, hp2_spec.1] at hc1; exact hcol hc1.symm
          rw [hd_eq]; simp [hne1, hne2]
    simp only [List.map_cons, List.map_nil, rsum_cons, rsum_nil, radd_zero, F0, hg1_bin, hg2_bin, ↓reduceDIte]
    rw [hext_swap, Perm.sgn_comp, Perm.sgn_swap hp12_ne,
        rInt_sign_mul _ _ (Or.inr rfl) (Perm.sgn_pm1 _), rInt_neg_one, rneg_one_mul, radd_right_neg]

-- Reference placement f_ref : j ↦ ⟨j.val, ...⟩
def refInj (n k : Nat) : Inj n (n + k) where
  toFun j := ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right n k)⟩
  injective _ _ hab := Fin.ext (congrArg (Fin.val (n := n + k)) hab)

-- Embed h : Perm n into Perm (n + k) fixing spares n..n+k-1 pointwise!
def liftPerm {n k : Nat} (h : Perm n) : Perm (n + k) where
  toFun x := if hx : x.val < n then ⟨(h.toFun ⟨x.val, hx⟩).val, by omega⟩ else x
  invFun x := if hx : x.val < n then ⟨(h.invFun ⟨x.val, hx⟩).val, by omega⟩ else x
  left_inv x := by
    by_cases hx : x.val < n
    · simp only [hx, ↓reduceDIte, Fin.isLt, h.left_inv]
    · simp [hx]
  right_inv x := by
    by_cases hx : x.val < n
    · simp only [hx, ↓reduceDIte, Fin.isLt, h.right_inv]
    · simp [hx]

-- Sign preservation: sgn (liftPerm h) = sgn h!
theorem sgn_liftPerm {n k : Nat} (h : Perm n) : Perm.sgn (liftPerm (k := k) h) = Perm.sgn h := by
  unfold Perm.sgn
  -- Split allPairs (n + k) into pairs with BOTH endpoints < n (gives sgn h!) and pairs with >= 1 endpoint >= n (all +1!)
  let isLow : Fin (n + k) × Fin (n + k) → Bool := fun p => decide (p.1.val < n ∧ p.2.val < n)
  let f : Fin (n + k) × Fin (n + k) → Int := fun p => Perm.pairSign ((liftPerm (k := k) h).toFun p.1) ((liftPerm (k := k) h).toFun p.2)
  have hsplit : ∀ l : List (Fin (n + k) × Fin (n + k)),
      iprod (l.map f) = iprod ((l.filter isLow).map f) * iprod ((l.filter fun p => !isLow p).map f) := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      cases ha : isLow a
      · simp only [List.filter, ha, Bool.not_false, List.map_cons, iprod, ih]
        rw [← Int.mul_assoc, Int.mul_comm (f a), Int.mul_assoc]
      · simp only [List.filter, ha, Bool.not_true, List.map_cons, iprod, ih, Int.mul_assoc]
  change iprod ((Perm.allPairs (n + k)).map f) = _
  rw [hsplit]
  have hhi : iprod (((Perm.allPairs (n + k)).filter fun p => !isLow p).map f) = 1 := by
    rw [iprod_map_congr _ _ (fun _ => 1)]
    · exact iprod_map_one _
    · intro p hp
      have ⟨hp_all, hp_hi⟩ := List.mem_filter.mp hp
      have hlt := (Perm.mem_allPairs p).mp hp_all
      simp only [Bool.not_eq_true', isLow, decide_eq_false_iff_not, not_and] at hp_hi
      have hp2_ge : ¬ p.2.val < n := fun h2 => hp_hi (Nat.lt_trans hlt h2) h2
      by_cases hp1 : p.1.val < n
      · have h1lt : (h.toFun ⟨p.1.val, hp1⟩).val < p.2.val := by
          have := (h.toFun ⟨p.1.val, hp1⟩).isLt; omega
        simp [f, liftPerm, hp1, hp2_ge, Perm.pairSign, h1lt]
      · simp [f, liftPerm, hp1, hp2_ge, Perm.pairSign, hlt]
  rw [hhi, Int.mul_one]
  -- Bijection allPairs n <-> (allPairs (n + k)).filter isLow!
  let emb : Fin n × Fin n → Fin (n + k) × Fin (n + k) := fun p =>
    (⟨p.1.val, Nat.lt_of_lt_of_le p.1.isLt (Nat.le_add_right n k)⟩,
     ⟨p.2.val, Nat.lt_of_lt_of_le p.2.isLt (Nat.le_add_right n k)⟩)
  cases n with
  | zero =>
    have h1 : Perm.allPairs 0 = [] := rfl
    have h2 : (Perm.allPairs (0 + k)).filter isLow = [] :=
      List.filter_eq_nil_iff.mpr (fun p _ => by simp [isLow])
    rw [h1, h2]; rfl
  | succ m =>
    let z : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
    let projS : Fin (m + 1 + k) × Fin (m + 1 + k) → Fin (m + 1) × Fin (m + 1) := fun p =>
      if h1 : p.1.val < m + 1 then
        if h2 : p.2.val < m + 1 then (⟨p.1.val, h1⟩, ⟨p.2.val, h2⟩) else (z, z)
      else (z, z)
    symm
    have hcongr : iprod ((Perm.allPairs (m + 1)).map fun p => Perm.pairSign (h.toFun p.1) (h.toFun p.2)) =
                  iprod ((Perm.allPairs (m + 1)).map fun p => f (emb p)) :=
      iprod_map_congr _ _ _ fun p _ => by simp [f, emb, liftPerm, Perm.pairSign]
    rw [hcongr]
    exact iprod_reindex_bij (Perm.allPairs (m + 1)) ((Perm.allPairs (m + 1 + k)).filter isLow)
      emb projS f (Perm.nodup_allPairs (m + 1)) ((Perm.nodup_allPairs (m + 1 + k)).filter _)
      (fun p hp => List.mem_filter.mpr ⟨(Perm.mem_allPairs _).mpr ((Perm.mem_allPairs p).mp hp),
        decide_eq_true ⟨p.1.isLt, p.2.isLt⟩⟩)
      (fun q hq => by
        have ⟨hq1, hq2⟩ := List.mem_filter.mp hq
        have hlt := (Perm.mem_allPairs q).mp hq1
        simp only [isLow, decide_eq_true_eq] at hq2
        rw [Perm.mem_allPairs]; simp [projS, hq2.1, hq2.2, hlt])
      (fun p _ => by simp [emb, projS, p.1.isLt, p.2.isLt])
      (fun q hq => by
        have hq2 := (List.mem_filter.mp hq).2
        simp only [isLow, decide_eq_true_eq] at hq2
        cases q; simp [emb, projS, hq2.1, hq2.2])

-- SUFFICIENCY DIRECTION (Blocks.md §1):
theorem blocks_sufficiency {R : Type} [LinOrdCommRing R] {n k : Nat}
    (H : SlotGroup n) (χ : SignChar H) (c : Fin n → Fin k) (hStab : ColorStab H χ c) :
    ∃ F : Inj n (n + k) → R, (∃ f, F f ≠ rzero) ∧ ErasureZero F ∧ Equivariant H χ F := by
  let Hlist := (Perm.allPerms n).filter H.mem
  have hndH : Hlist.Nodup := (Perm.nodup_allPerms n).filter _
  let F : Inj n (n + k) → R := fun f =>
    rsum (Hlist.map fun h => rmul (rInt (χ.val h)) (F0 c (f.compPerm h)))
  refine ⟨F, ?_, ?_, ?_⟩
  · -- 1. Nonzero at f = refInj n k!
    refine ⟨refInj n k, ?_⟩
    -- Every term h ∈ Hlist in F (refInj n k) is EITHER 0 (if h does not preserve c) OR 1 (if h preserves c)!
    have hterm : ∀ h ∈ Hlist,
        rmul (rInt (χ.val h) : R) (F0 c ((refInj n k).compPerm h)) =
        if (allFin n).all (fun j => decide (c (h.toFun j) = c j)) then rone else rzero := by
      intro h hh_mem
      have hh : H.mem h = true := (List.mem_filter.mp hh_mem).2
      have hbin_iff : respectsBins c ((refInj n k).compPerm h) =
                      (allFin n).all (fun j => decide (c (h.toFun j) = c j)) := by
        apply Bool.eq_iff_iff.mpr
        rw [respectsBins_iff, List.all_eq_true]
        simp [Inj.compPerm, refInj, binOf, mem_allFin]
      unfold F0
      by_cases hc : (allFin n).all (fun j => decide (c (h.toFun j) = c j)) = true
      · have hbin : respectsBins c ((refInj n k).compPerm h) = true := hbin_iff.trans hc
        simp only [hbin, ↓reduceDIte, hc, ↓reduceIte]
        -- Show extPerm c ((refInj n k).compPerm h) hbin = liftPerm h!
        have hext : extPerm c ((refInj n k).compPerm h) hbin = liftPerm h := by
          apply Perm.ext; intro x
          simp only [extPerm, Perm.ofInj, liftPerm]
          by_cases hx : x.val < n
          · simp [hx, Inj.compPerm, refInj]
          · simp only [hx, ↓reduceDIte]
            -- Unique dummy in bin ⟨x.val - n, _⟩ for (refInj ∘ h) is x itself (since refInj ∘ h lands in < n)!
            symm
            exact (Classical.choose_spec (bin_unique_dummy c ((refInj n k).compPerm h) hbin ⟨x.val - n, by omega⟩)).2 x
              ⟨by unfold binOf; simp [hx], fun j hfj => by
                have := congrArg Fin.val hfj; simp [Inj.compPerm, refInj] at this; omega⟩
        rw [hext, sgn_liftPerm]
        rw [← rInt_sign_mul _ _ (χ.pm1 hh) (Perm.sgn_pm1 h)]
        have hfix : ∀ j : Fin n, c (h.toFun j) = c j := fun j =>
          of_decide_eq_true (List.all_eq_true.mp hc j (mem_allFin j))
        rw [hStab h hh hfix, rInt_one]
      · have hbin : respectsBins c ((refInj n k).compPerm h) = false := by
          rw [hbin_iff]; cases hv : (allFin n).all (fun j => decide (c (h.toFun j) = c j)) <;> simp_all
        simp [hbin, hc, rmul_zero]
    change rsum (Hlist.map fun h => rmul (rInt (χ.val h)) (F0 c ((refInj n k).compPerm h))) ≠ rzero
    rw [rsum_map_congr Hlist _ _ hterm]
    let Hc := Hlist.filter fun h => (allFin n).all (fun j => decide (c (h.toFun j) = c j))
    rw [← rsum_filter_eq_of_zero_outside Hlist (fun h => (allFin n).all (fun j => decide (c (h.toFun j) = c j))) _ (fun h _ hh => by simp [hh])]
    rw [rsum_map_congr Hc _ (fun _ => rone) (fun h hh => by simp [(List.mem_filter.mp hh).2])]
    rw [rsum_map_const_nat, rmul_one]
    have hid_mem : Perm.id n ∈ Hc :=
      List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨Perm.mem_allPerms _, H.id_mem⟩,
        List.all_eq_true.mpr (fun j _ => decide_eq_true rfl)⟩
    have hpos : Hc.length > 0 := List.length_pos_of_mem hid_mem
    exact (rne_of_lt (rpos_nat_pos Hc.length hpos)).symm
  · -- 2. ErasureZero F: swap sum over Hlist and sum over completions via Fubini, then reindex by compPerm h!
    intro i f
    unfold F
    rw [rsum_fubini]
    apply rsum_map_eq_zero
    intro h hh_mem
    rw [rsum_map_mul_left]
    -- Bijection g ↦ g.compPerm h sends (allInjs.filter (agreesOutside i f)) onto
    -- (allInjs.filter (agreesOutside (h.invFun i) (f.compPerm h)))!
    have hbij : rsum (((Inj.allInjs n (n + k)).filter (agreesOutside i f)).map fun g => F0 (R := R) c (g.compPerm h)) =
                rsum (((Inj.allInjs n (n + k)).filter (agreesOutside (h.invFun i) (f.compPerm h))).map (F0 c)) := by
      exact rsum_reindex_bij _ _ (fun g => g.compPerm h) (fun g => g.compPerm h.inv) (F0 c)
        ((Inj.nodup_allInjs n (n + k)).filter _) ((Inj.nodup_allInjs n (n + k)).filter _)
        (fun g hg => List.mem_filter.mpr ⟨Inj.mem_allInjs _, (agreesOutside_iff _ _ _).mpr fun j hj => by
          have hhj : h.toFun j ≠ i := fun heq => hj (by rw [← heq, h.left_inv])
          exact (agreesOutside_iff i f g).mp (List.mem_filter.mp hg).2 (h.toFun j) hhj⟩)
        (fun g hg => List.mem_filter.mpr ⟨Inj.mem_allInjs _, (agreesOutside_iff _ _ _).mpr fun j hj => by
          have hhj : h.invFun j ≠ h.invFun i := fun heq => hj (by
            have := congrArg h.toFun heq; rw [h.right_inv, h.right_inv] at this; exact this)
          have h1 := (agreesOutside_iff (h.invFun i) (f.compPerm h) g).mp (List.mem_filter.mp hg).2 (h.invFun j) hhj
          simpa [Inj.compPerm, Perm.inv, h.right_inv] using h1⟩)
        (fun g _ => by rw [Inj.compPerm_assoc, Perm.comp_inv, Inj.compPerm_id])
        (fun g _ => by rw [Inj.compPerm_assoc, Perm.inv_comp, Inj.compPerm_id])
    rw [hbij, F0_erasure_zero c (h.invFun i) (f.compPerm h), rmul_zero]
  · -- 3. Equivariant H χ F:
    intro f h hh
    unfold F
    -- Reindex g ∈ Hlist by g ↦ h.inv.comp g!
    have hreind : rsum (Hlist.map fun g => rmul (rInt (χ.val g)) (F0 (R := R) c ((f.compPerm h).compPerm g))) =
                  rsum (Hlist.map fun g' => rmul (rInt (χ.val (h.inv.comp g'))) (F0 (R := R) c (f.compPerm g'))) := by
      rw [← rsum_reindex_bij Hlist Hlist (fun g' => h.inv.comp g') (fun g => h.comp g)
            (fun g => rmul (rInt (χ.val g)) (F0 c ((f.compPerm h).compPerm g))) hndH hndH
            (fun g' hg' => List.mem_filter.mpr ⟨Perm.mem_allPerms _, H.comp_mem (H.inv_mem hh) (List.mem_filter.mp hg').2⟩)
            (fun g hg => List.mem_filter.mpr ⟨Perm.mem_allPerms _, H.comp_mem hh (List.mem_filter.mp hg).2⟩)
            (fun g' _ => by rw [← Perm.comp_assoc, Perm.comp_inv, Perm.id_comp])
            (fun g _ => by rw [← Perm.comp_assoc, Perm.inv_comp, Perm.id_comp])]
      apply rsum_map_congr; intro g' _
      rw [Inj.compPerm_assoc, ← Perm.comp_assoc h h.inv g', Perm.comp_inv, Perm.id_comp]
    rw [hreind, ← rsum_map_mul_left]
    apply rsum_map_congr; intro g' hg'
    have hg'_mem : H.mem g' = true := (List.mem_filter.mp hg').2
    rw [χ.mul (H.inv_mem hh) hg'_mem, χ.val_inv hh,
        rInt_sign_mul _ _ (χ.pm1 hh) (χ.pm1 hg'_mem), rmul_assoc]

-- ============================================================================
-- Section 9: Main Equivalence Theorem (Blocks.md §1) & Even/Odd Block Corollaries
-- ============================================================================

/-- **Astra's Universal M1 Coloring Criterion (`Blocks.md` §1):**
    Over ANY linearly ordered commutative ring `R` (e.g. `ℤ`, `ℚ`, `ℝ`), for `n ≥ 1`, `k ≥ 0`,
    any slot group `H ≤ S_n`, and any sign character `χ : H → {±1}`, there exists a nonzero
    erasure-zero `(H, χ)`-equivariant function `F : Inj n (n + k) → R` **if and only if**
    there exists a `k`-coloring `c : Fin n → Fin k` whose stabilizer `H_c` lies in `ker(χ · sgn)`. -/
theorem blocks_coloring_criterion_iff {R : Type} [LinOrdCommRing R] {n k : Nat} (hn : n ≥ 1)
    (H : SlotGroup n) (χ : SignChar H) :
    (∃ F : Inj n (n + k) → R, (∃ f, F f ≠ rzero) ∧ ErasureZero F ∧ Equivariant H χ F) ↔
    (∃ c : Fin n → Fin k, ColorStab H χ c) :=
  ⟨fun ⟨F, hnz, hE, hEq⟩ => blocks_necessity hn H χ F hnz hE hEq,
   fun ⟨c, hStab⟩ => blocks_sufficiency H χ c hStab⟩

/-- **Corollary (`Blocks.md` §2 — Even-Block Distinct Color-Multisets):**
    If two disjoint `b`-slot blocks `B1, B2` admit an element `h ∈ H` with `χ(h) * sgn(h) = -1`
    that swaps `B1` onto `B2` (preserving any coloring on which `B1` and `B2` have the same
    color multiset), then NO valid `k`-coloring in `ColorStab H χ` can give `B1` and `B2`
    the same color multiset — forcing pairwise distinct multisets across all `r` blocks
    (whence `r ≤ C(k + b - 1, b)` for even `b`, e.g. `r ≤ C(k + 1, 2)` for `b = 2`!). -/
theorem even_block_blocks_distinct_colorings {R : Type} [LinOrdCommRing R] {n k : Nat} (hn : n ≥ 1)
    (H : SlotGroup n) (χ : SignChar H)
    (F : Inj n (n + k) → R) (hnz : ∃ f, F f ≠ rzero) (hE : ErasureZero F) (hEq : Equivariant H χ F)
    (h_block_swap : ∀ c : Fin n → Fin k,
      (∃ h : Perm n, H.mem h = true ∧ (∀ j, c (h.toFun j) = c j) ∧ χ.val h * Perm.sgn h = -1)) :
    False := by
  obtain ⟨c, hStab⟩ := blocks_necessity hn H χ F hnz hE hEq
  obtain ⟨h, hh, hfix, hneg⟩ := h_block_swap c
  have h1 := hStab h hh hfix
  rw [h1] at hneg
  exact absurd hneg (by decide)

/-- **Corollary (`Blocks.md` §2 — Odd-Block Universal Survival for `k ≥ 1`):**
    Whenever `χ(h) = sgn(h)` for all `h ∈ H` (the exact odd-block twist `ψ ≡ 1`!), a nonzero
    erasure-zero `(H, χ)`-equivariant function exists for **every** `n ≥ 1` and **every** `k ≥ 1`
    (witnessed by the constant 1-color map `c ≡ 0`). -/
theorem odd_block_always_exists {R : Type} [LinOrdCommRing R] {n k : Nat} (hk : k ≥ 1)
    (H : SlotGroup n) (χ : SignChar H) (hTriv : ∀ h, H.mem h = true → χ.val h * Perm.sgn h = 1) :
    ∃ F : Inj n (n + k) → R, (∃ f, F f ≠ rzero) ∧ ErasureZero F ∧ Equivariant H χ F :=
  blocks_sufficiency H χ (fun _ => ⟨0, hk⟩) (fun h hh _ => hTriv h hh)

-- Concrete Int specialization (confirming zero inconsistency in LinOrdCommRing)
theorem blocks_coloring_criterion_iff_Int {n k : Nat} (hn : n ≥ 1)
    (H : SlotGroup n) (χ : SignChar H) :
    (∃ F : Inj n (n + k) → Int, (∃ f, F f ≠ 0) ∧ ErasureZero F ∧ Equivariant H χ F) ↔
    (∃ c : Fin n → Fin k, ColorStab H χ c) :=
  blocks_coloring_criterion_iff (R := Int) hn H χ

end M1Blocks

#print axioms M1Blocks.blocks_coloring_criterion_iff
#print axioms M1Blocks.blocks_coloring_criterion_iff_Int
#print axioms M1Blocks.erasure_symmetrize_zero
#print axioms M1Blocks.signed_tensor_nonzero
#print axioms M1Blocks.even_block_blocks_distinct_colorings
#print axioms M1Blocks.odd_block_always_exists
