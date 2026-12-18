/-
  BlocksOrbitRigidity.lean — Pure-Kernel Lean 4.36.0 Formalization of Astra's Blocks.md §3
  ("One positive orbit forces private spares in even width", 15 Dec 2026)

  Zero Mathlib dependencies (pure Lean 4 Init), zero `sorry`, zero `native_decide`,
  zero custom axioms — trust base limited strictly to `[propext, Classical.choice, Quot.sound]`.

  Proves for all even block sizes b >= 2 and r >= 3 blocks over any linearly ordered commutative
  ring R (instantiated concretely to Int):
    1. Private spares bound: k >= r (Lagrange + Legendre v_2(k!) = k - popcount(k) + 4-cycle
       coset fixed-point obstruction + commutator 3-cycles + alternating-group merging).
    2. Exact bin rigidity at equality k = r: canonical partition into r bins of size b + 1,
       G-invariance of the bin partition, exact support, and exact sign/value formula.
-/

namespace M1Orbit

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
  lt_trichotomy : ∀ a b : R, lt a b ∨ a = b ∨ lt b a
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
  lt_trichotomy := fun a b => by omega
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


-- ============================================================================
-- Section 6: Finite Group Theory on Perm m, Lagrange, Legendre & 4-Cycle Obstruction
-- ============================================================================

structure SlotGroup (m : Nat) where
  mem : Perm m → Bool
  id_mem : mem (Perm.id m) = true
  comp_mem : ∀ {g h}, mem g = true → mem h = true → mem (g.comp h) = true
  inv_mem : ∀ {g}, mem g = true → mem g.inv = true

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : fact n ≥ 1 := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih => unfold fact; exact Nat.mul_pos (Nat.succ_pos n) ih

-- Cardinality of Perm.allPerms k = k!
theorem nodup_flatMap_disjoint {α β : Type} (la : List α) (f : α → List β)
    (hnda : la.Nodup) (hndf : ∀ a ∈ la, (f a).Nodup)
    (hdisj : ∀ a₁ ∈ la, ∀ a₂ ∈ la, a₁ ≠ a₂ → ∀ b, b ∈ f a₁ → b ∉ f a₂) :
    (la.flatMap f).Nodup := by
  induction la with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    have ⟨ha_not, ht_nd⟩ := List.nodup_cons.mp hnda
    simp only [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨hndf a (List.mem_cons_self ..),
      ih ht_nd (fun x hx => hndf x (List.mem_cons_of_mem a hx))
        (fun x hx y hy hne => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hne), ?_⟩
    intro b hb1 b2 hb2 heq
    subst heq
    obtain ⟨a', ha', hb'⟩ := List.mem_flatMap.mp hb2
    have hne : a ≠ a' := fun h => ha_not (h ▸ ha')
    exact hdisj a (List.mem_cons_self ..) a' (List.mem_cons_of_mem a ha') hne b hb1 hb'

theorem length_flatMap_const {α β : Type} (la : List α) (f : α → List β) (c : Nat)
    (hc : ∀ a ∈ la, (f a).length = c) :
    (la.flatMap f).length = la.length * c := by
  induction la with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hc a (List.mem_cons_self ..), ih (fun x hx => hc x (List.mem_cons_of_mem a hx))]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem card_allPerms (k : Nat) : (Perm.allPerms k).length = fact k := by
  induction k with
  | zero =>
    have hnd := Perm.nodup_allPerms 0
    have h1 := nodup_length_le_of_subset hnd (l₂ := [Perm.id 0]) (fun σ _ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact Perm.ext fun i => Fin.elim0 i)
    have h2 := nodup_length_le_of_subset (l₁ := [Perm.id 0]) (by simp)
      (fun σ hσ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
        subst hσ; exact Perm.mem_allPerms _)
    simp only [List.length_cons, List.length_nil] at h1 h2
    unfold fact; omega
  | succ k ih =>
    let last : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    let liftK (ρ : Perm k) : Perm (k + 1) :=
      { toFun := fun i => if h : i.val < k then ⟨(ρ.toFun ⟨i.val, h⟩).val, Nat.lt_succ_of_lt (ρ.toFun _).isLt⟩ else last
        invFun := fun i => if h : i.val < k then ⟨(ρ.invFun ⟨i.val, h⟩).val, Nat.lt_succ_of_lt (ρ.invFun _).isLt⟩ else last
        left_inv := fun i => by
          by_cases h : i.val < k
          · simp only [h, ↓reduceDIte, Fin.isLt, ρ.left_inv]
          · have hi : i = last := Fin.ext (by simp [last]; omega)
            simp [hi, last]
        right_inv := fun i => by
          by_cases h : i.val < k
          · simp only [h, ↓reduceDIte, Fin.isLt, ρ.right_inv]
          · have hi : i = last := Fin.ext (by simp [last]; omega)
            simp [hi, last] }
    let fromPair (y : Fin (k + 1)) (ρ : Perm k) : Perm (k + 1) :=
      (Perm.swap y last).comp (liftK ρ)
    have hfrom_last : ∀ y ρ, (fromPair y ρ).toFun last = y := by
      intro y ρ
      simp [fromPair, Perm.comp, liftK, last, Perm.swap]
    have hfrom_inj : ∀ y₁ ρ₁ y₂ ρ₂, fromPair y₁ ρ₁ = fromPair y₂ ρ₂ → y₁ = y₂ ∧ ρ₁ = ρ₂ := by
      intro y₁ ρ₁ y₂ ρ₂ heq
      have hy : y₁ = y₂ := by
        have h := congrArg (fun p => p.toFun last) heq
        rw [hfrom_last, hfrom_last] at h
        exact h
      subst hy
      refine ⟨rfl, ?_⟩
      have hl : liftK ρ₁ = liftK ρ₂ := by
        have h := congrArg (Perm.comp (Perm.swap y₁ last)) heq
        simp only [fromPair, ← Perm.comp_assoc, Perm.swap_self_comp, Perm.id_comp] at h
        exact h
      apply Perm.ext; intro i
      have h := congrArg (fun p => (p.toFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val) hl
      simp only [liftK, i.isLt, ↓reduceDIte] at h
      exact Fin.ext h
    let L := (allFin (k + 1)).flatMap fun y => (Perm.allPerms k).map (fromPair y)
    have hndL : L.Nodup := nodup_flatMap_disjoint (allFin (k + 1)) _ (allFin_nodup (k + 1))
      (fun y _ => nodup_map_on (Perm.nodup_allPerms k) (fun _ _ _ _ h => (hfrom_inj _ _ _ _ h).2))
      (fun y₁ _ y₂ _ hne σ h1 h2 => by
        obtain ⟨ρ₁, _, rfl⟩ := List.mem_map.mp h1
        obtain ⟨ρ₂, _, heq⟩ := List.mem_map.mp h2
        exact hne (hfrom_inj _ _ _ _ heq.symm).1)
    have hsame : ∀ σ : Perm (k + 1), σ ∈ Perm.allPerms (k + 1) ↔ σ ∈ L := by
      intro σ; constructor
      · intro _
        let y := σ.toFun last
        let τ := (Perm.swap y last).comp σ
        have hτ_last : τ.toFun last = last := by
          simp [τ, y, Perm.comp, Perm.swap]
        have hτ_lt : ∀ i : Fin k, (τ.toFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < k := by
          intro i
          have hne : τ.toFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ last := fun heq => by
            have := τ.inj (heq.trans hτ_last.symm)
            have hv := congrArg Fin.val this; simp [last] at hv; omega
          have hlt := (τ.toFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).isLt
          have hnv : (τ.toFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ k := fun h => hne (Fin.ext h)
          omega
        let ρ : Perm k := Perm.ofInj (fun i => ⟨(τ.toFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val, hτ_lt i⟩)
          (fun a b hab => by
            have h1 : τ.toFun ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ = τ.toFun ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ :=
              Fin.ext (congrArg (Fin.val (n := k)) hab)
            exact Fin.ext (congrArg (Fin.val (n := k + 1)) (τ.inj h1)))
        have hlift_eq : liftK ρ = τ := by
          apply Perm.ext; intro i
          by_cases h : i.val < k
          · simp only [liftK, h, ↓reduceDIte, ρ, Perm.ofInj]
          · have hi : i = last := Fin.ext (by simp [last]; omega)
            subst hi; simp [liftK, last, hτ_last]
        have hσ_eq : fromPair y ρ = σ := by
          simp only [fromPair, hlift_eq, τ, ← Perm.comp_assoc, Perm.swap_self_comp, Perm.id_comp]
        exact List.mem_flatMap.mpr ⟨y, mem_allFin y, List.mem_map.mpr ⟨ρ, Perm.mem_allPerms ρ, hσ_eq⟩⟩
      · intro _; exact Perm.mem_allPerms σ
    have h1 := nodup_length_le_of_subset (Perm.nodup_allPerms (k + 1)) (fun x hx => (hsame x).mp hx)
    have h2 := nodup_length_le_of_subset hndL (fun x hx => (hsame x).mpr hx)
    have hLlen : L.length = (k + 1) * (Perm.allPerms k).length := by
      have h := length_flatMap_const (allFin (k + 1)) (fun y => (Perm.allPerms k).map (fromPair y))
        (Perm.allPerms k).length (fun _ _ => List.length_map ..)
      simp only [allFin, List.length_finRange] at h
      exact h
    rw [ih] at hLlen; unfold fact; omega

-- Subgroup left-coset partition (Lagrange's theorem + exact coset representative list!)
theorem subgroup_cosets {m : Nat} (H : SlotGroup m) :
    ∀ (L : List (Perm m)), L.Nodup →
      (∀ g ∈ L, ∀ h, H.mem h = true → g.comp h ∈ L) →
      ∃ reps : List (Perm m),
        reps.Nodup ∧
        (∀ r ∈ reps, r ∈ L) ∧
        (∀ r₁ ∈ reps, ∀ r₂ ∈ reps, r₁ ≠ r₂ → H.mem (r₁.inv.comp r₂) = false) ∧
        (∀ g ∈ L, ∃ r ∈ reps, H.mem (r.inv.comp g) = true) ∧
        L.length = reps.length * ((Perm.allPerms m).filter H.mem).length := by
  let Hlist := (Perm.allPerms m).filter H.mem
  have hndH : Hlist.Nodup := (Perm.nodup_allPerms m).filter _
  intro L
  induction hlen : L.length using Nat.strongRecOn generalizing L with
  | ind n ih =>
    intro hndL hclosed
    cases L with
    | nil =>
      exact ⟨[], List.nodup_nil, (fun _ h => by cases h), (fun _ h => by cases h),
        (fun _ h => by cases h), by rw [← hlen]; simp⟩
    | cons g0 tl =>
      let L0 := g0 :: tl
      let C := L0.filter fun x => H.mem (g0.inv.comp x)
      let R := L0.filter fun x => !H.mem (g0.inv.comp x)
      -- C bijects with Hlist via h ↦ g0.comp h!
      have hC_len : C.length = Hlist.length := by
        have hndC : C.Nodup := hndL.filter _
        have hndM : (Hlist.map (g0.comp ·)).Nodup := nodup_map_on hndH fun a _ b _ hab => by
          have := congrArg (Perm.comp g0.inv) hab
          rw [← Perm.comp_assoc, Perm.inv_comp, Perm.id_comp, ← Perm.comp_assoc, Perm.inv_comp, Perm.id_comp] at this
          exact this
        have hsame : ∀ x, x ∈ C ↔ x ∈ Hlist.map (g0.comp ·) := by
          intro x; constructor
          · intro hx
            have hxh := (List.mem_filter.mp hx).2
            exact List.mem_map.mpr ⟨g0.inv.comp x, List.mem_filter.mpr ⟨Perm.mem_allPerms _, hxh⟩, by
              rw [← Perm.comp_assoc, Perm.comp_inv, Perm.id_comp]⟩
          · intro hx
            obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hx
            have hhm := (List.mem_filter.mp hh).2
            refine List.mem_filter.mpr ⟨hclosed g0 (List.mem_cons_self ..) h hhm, ?_⟩
            rw [← Perm.comp_assoc, Perm.inv_comp, Perm.id_comp]; exact hhm
        have h1 := nodup_length_le_of_subset hndC (fun x hx => (hsame x).mp hx)
        have h2 := nodup_length_le_of_subset hndM (fun x hx => (hsame x).mpr hx)
        simp only [List.length_map] at h1 h2; omega
      have hg0_C : g0 ∈ C := List.mem_filter.mpr ⟨List.mem_cons_self .., by rw [Perm.inv_comp]; exact H.id_mem⟩
      have hC_pos : C.length ≥ 1 := List.length_pos_of_mem hg0_C
      have hsplit_len : C.length + R.length = L0.length := length_filter_add_not (fun x => H.mem (g0.inv.comp x)) L0
      have hR_lt : R.length < n := by rw [← hlen]; change R.length < L0.length; omega
      have hR_closed : ∀ g ∈ R, ∀ h, H.mem h = true → g.comp h ∈ R := by
        intro g hg h hh
        have ⟨hgL, hgN⟩ := List.mem_filter.mp hg
        refine List.mem_filter.mpr ⟨hclosed g hgL h hh, ?_⟩
        simp only [Bool.not_eq_true'] at hgN ⊢
        cases hc : H.mem (g0.inv.comp (g.comp h))
        · rfl
        · exfalso
          have h1 := H.comp_mem hc (H.inv_mem hh)
          rw [Perm.comp_assoc, Perm.comp_assoc, Perm.comp_inv, Perm.comp_id] at h1
          rw [h1] at hgN; cases hgN
      obtain ⟨reps', hnd', hin', hdisj', hcov', hlen'⟩ := ih R.length hR_lt R rfl (hndL.filter _) hR_closed
      refine ⟨g0 :: reps', ?_, ?_, ?_, ?_, ?_⟩
      · refine List.nodup_cons.mpr ⟨fun hm => ?_, hnd'⟩
        have hRmem := hin' g0 hm
        have hN := (List.mem_filter.mp hRmem).2
        simp only [Bool.not_eq_true', Perm.inv_comp, H.id_mem] at hN; cases hN
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact List.mem_cons_self ..
        · exact (List.mem_filter.mp (hin' r hr')).1
      · intro r₁ hr₁ r₂ hr₂ hne
        rcases List.mem_cons.mp hr₁ with rfl | hr₁' <;> rcases List.mem_cons.mp hr₂ with rfl | hr₂'
        · exact False.elim (hne rfl)
        · have hN := (List.mem_filter.mp (hin' r₂ hr₂')).2
          simpa [Bool.not_eq_true'] using hN
        · have hN := (List.mem_filter.mp (hin' r₁ hr₁')).2
          simp only [Bool.not_eq_true'] at hN
          cases hc : H.mem (r₁.inv.comp r₂)
          · rfl
          · exfalso
            have hi := H.inv_mem hc
            have heq : (r₁.inv.comp r₂).inv = r₂.inv.comp r₁ :=
              Perm.ext fun i => by simp [Perm.inv, Perm.comp]
            rw [heq] at hi; rw [hi] at hN; cases hN
        · exact hdisj' r₁ hr₁' r₂ hr₂' hne
      · intro g hg
        by_cases hcg : H.mem (g0.inv.comp g) = true
        · exact ⟨g0, List.mem_cons_self .., hcg⟩
        · have hgR : g ∈ R := List.mem_filter.mpr ⟨hg, by cases h : H.mem (g0.inv.comp g) <;> simp_all⟩
          obtain ⟨r, hr, hrg⟩ := hcov' g hgR
          exact ⟨r, List.mem_cons_of_mem g0 hr, hrg⟩
      · simp only [List.length_cons]
        rw [← hlen]
        change L0.length = (reps'.length + 1) * Hlist.length
        change R.length = reps'.length * Hlist.length at hlen'
        rw [Nat.add_mul, Nat.one_mul]
        omega

-- Legendre's 2-adic valuation v2 and binary popcount
def v2 (n : Nat) : Nat :=
  if h : n > 0 ∧ n % 2 = 0 then 1 + v2 (n / 2) else 0
termination_by n

def popcount (n : Nat) : Nat :=
  if h : n > 0 then (n % 2) + popcount (n / 2) else 0
termination_by n

theorem v2_odd {n : Nat} (ho : n % 2 = 1) : v2 n = 0 := by
  rw [v2]; have : ¬ (n > 0 ∧ n % 2 = 0) := by omega
  simp [this]

theorem v2_two_mul {n : Nat} (hn : n ≥ 1) : v2 (2 * n) = 1 + v2 n := by
  conv => lhs; rw [v2]
  have h : 2 * n > 0 ∧ (2 * n) % 2 = 0 := by omega
  simp [h]

theorem v2_mul : ∀ a b : Nat, a ≥ 1 → b ≥ 1 → v2 (a * b) = v2 a + v2 b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a iha =>
    intro b ha hb
    by_cases hae : a % 2 = 0
    · have ha' : a / 2 ≥ 1 := by omega
      have hlt : a / 2 < a := by omega
      have heq : a = 2 * (a / 2) := by omega
      conv => lhs; rw [heq, Nat.mul_assoc]
      rw [v2_two_mul (Nat.mul_pos ha' hb), iha (a / 2) hlt b ha' hb]
      conv => rhs; rw [heq, v2_two_mul ha']
      omega
    · have hao : a % 2 = 1 := by omega
      rw [v2_odd hao, Nat.zero_add]
      induction b using Nat.strongRecOn with
      | ind b ihb =>
        by_cases hbe : b % 2 = 0
        · have hb' : b / 2 ≥ 1 := by omega
          have hlt : b / 2 < b := by omega
          have heq : b = 2 * (b / 2) := by omega
          have hmul : a * b = 2 * (a * (b / 2)) := by
            conv => lhs; rw [heq]
            rw [← Nat.mul_assoc, Nat.mul_comm a 2, Nat.mul_assoc]
          rw [hmul, v2_two_mul (Nat.mul_pos ha hb'), ihb (b / 2) hlt hb']
          conv => rhs; rw [heq, v2_two_mul hb']
        · have hbo : b % 2 = 1 := by omega
          have hprod_odd : (a * b) % 2 = 1 := by
            have : (a * b) % 2 = ((a % 2) * (b % 2)) % 2 := Nat.mul_mod a b 2
            rw [hao, hbo] at this; exact this
          rw [v2_odd hprod_odd, v2_odd hbo]

theorem v2_two_pow (e : Nat) : v2 (2 ^ e) = e := by
  induction e with
  | zero => rw [Nat.pow_zero]; exact v2_odd (by decide)
  | succ e ih =>
    rw [Nat.pow_succ, Nat.mul_comm, v2_two_mul (Nat.pow_pos (by decide)), ih]; omega

theorem popcount_zero : popcount 0 = 0 := by rw [popcount]; simp

theorem popcount_pos {n : Nat} (hn : n ≥ 1) : popcount n ≥ 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [popcount]
    have hgt : n > 0 := hn
    simp only [hgt, ↓reduceDIte]
    by_cases ho : n % 2 = 1
    · omega
    · have hd : n / 2 ≥ 1 := by omega
      have := ih (n / 2) (by omega) hd
      omega

theorem popcount_succ_add_v2_succ : ∀ k : Nat, popcount (k + 1) + v2 (k + 1) = popcount k + 1 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hke : k % 2 = 0
    · have ho : (k + 1) % 2 = 1 := by omega
      rw [v2_odd ho, Nat.add_zero]
      conv => lhs; rw [popcount]
      have hgt1 : k + 1 > 0 := Nat.succ_pos k
      simp only [hgt1, ↓reduceDIte, ho]
      have hdiv : (k + 1) / 2 = k / 2 := by omega
      rw [hdiv]
      by_cases hk0 : k = 0
      · subst hk0; simp [popcount_zero]
      · conv => rhs; rw [popcount]
        have hgtk : k > 0 := by omega
        simp [hgtk, hke]; omega
    · have hko : k % 2 = 1 := by omega
      let m := k / 2
      have hk_eq : k = 2 * m + 1 := by omega
      have hkp1_eq : k + 1 = 2 * (m + 1) := by omega
      have hv : v2 (k + 1) = 1 + v2 (m + 1) := by rw [hkp1_eq, v2_two_mul (Nat.succ_pos m)]
      have hp1 : popcount (k + 1) = popcount (m + 1) := by
        rw [popcount]
        have hgt : k + 1 > 0 := Nat.succ_pos k
        have hev : (k + 1) % 2 = 0 := by omega
        have hd : (k + 1) / 2 = m + 1 := by omega
        simp [hgt, hev, hd]
      have hpk : popcount k = 1 + popcount m := by
        rw [popcount]
        have hgt : k > 0 := by omega
        have hd : k / 2 = m := rfl
        simp [hgt, hko, hd]
      have hih := ih m (by omega)
      omega

theorem v2_fact_add_popcount (k : Nat) : v2 (fact k) + popcount k = k := by
  induction k with
  | zero =>
    unfold fact
    rw [v2_odd (by decide), popcount_zero]
  | succ k ih =>
    unfold fact
    rw [v2_mul (k + 1) (fact k) (Nat.succ_pos k) (fact_pos k)]
    have hcarry := popcount_succ_add_v2_succ k
    omega

theorem popcount_three : popcount 3 = 2 := by
  rw [popcount]; simp only [Nat.zero_lt_succ, ↓reduceDIte]
  have : (3 : Nat) % 2 = 1 := rfl
  have h1 : (3 : Nat) / 2 = 1 := rfl
  rw [this, h1, popcount]; simp only [Nat.zero_lt_succ, ↓reduceDIte]
  have h2 : (1 : Nat) % 2 = 1 := rfl
  have h3 : (1 : Nat) / 2 = 0 := rfl
  rw [h2, h3, popcount_zero]

-- Helper: stripping an order-4 bijection on an odd-length Nodup list forces a fixed point!
theorem order4_fixed_point {α : Type} [DecidableEq α] (f : α → α) :
    ∀ (L : List α), L.Nodup → L.length % 2 = 1 →
      (∀ x ∈ L, f x ∈ L) → (∀ x ∈ L, f (f (f (f x))) = x) →
      ∃ x ∈ L, f x = x := by
  intro L
  induction hlen : L.length using Nat.strongRecOn generalizing L with
  | ind n ih =>
    intro hnd hodd hcl hord
    cases L with
    | nil => simp only [List.length_nil] at hlen; rw [← hlen] at hodd; simp at hodd
    | cons a tl =>
      let L0 := a :: tl
      have ha_mem : a ∈ L0 := List.mem_cons_self ..
      by_cases h1 : f a = a
      · exact ⟨a, ha_mem, h1⟩
      · have hfa_mem : f a ∈ L0 := hcl a ha_mem
        have hfinj : ∀ x ∈ L0, ∀ y ∈ L0, f x = f y → x = y := by
          intro x hx y hy hxy
          have := congrArg (fun z => f (f (f z))) hxy
          rw [hord x hx, hord y hy] at this; exact this
        by_cases h2 : f (f a) = a
        · -- 2-orbit {a, f a}: remove both and induct!
          let R := L0.filter fun x => decide (x ≠ a ∧ x ≠ f a)
          have hR_len : R.length + 2 = L0.length := by
            have h := length_filter_add_not (fun x => decide (x ≠ a ∧ x ≠ f a)) L0
            let C := L0.filter fun x => !decide (x ≠ a ∧ x ≠ f a)
            have hsame : ∀ x, x ∈ C ↔ x ∈ [a, f a] := by
              intro x; simp only [C, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · intro ⟨_, hn⟩; by_cases hxa : x = a; exact Or.inl hxa
                by_cases hxf : x = f a; exact Or.inr hxf
                simp [hxa, hxf] at hn
              · rintro (rfl | rfl)
                · exact ⟨ha_mem, by simp⟩
                · exact ⟨hfa_mem, by simp⟩
            have hnd2 : ([a, f a] : List α).Nodup := by simp [Ne.symm h1]
            have hle1 : C.length ≤ 2 := nodup_length_le_of_subset (hnd.filter _) (fun x hx => (hsame x).mp hx)
            have hle2 : 2 ≤ C.length := nodup_length_le_of_subset hnd2 (fun x hx => (hsame x).mpr hx)
            have hsplit : R.length + C.length = L0.length := h
            omega
          have hR_cl : ∀ x ∈ R, f x ∈ R := by
            intro x hx
            have ⟨hxL, hxp⟩ := List.mem_filter.mp hx
            simp only [decide_eq_true_eq] at hxp
            refine List.mem_filter.mpr ⟨hcl x hxL, decide_eq_true ⟨?_, ?_⟩⟩
            · intro hfx; exact hxp.2 (hfinj x hxL (f a) hfa_mem (hfx.trans h2.symm))
            · intro hfx; exact hxp.1 (hfinj x hxL a ha_mem hfx)
          have hR_odd : R.length % 2 = 1 := by
            rw [← hlen] at hodd; change L0.length % 2 = 1 at hodd; omega
          obtain ⟨x, hxR, hfx⟩ := ih R.length (by rw [← hlen]; change R.length < L0.length; omega)
            R rfl (hnd.filter _) hR_odd hR_cl (fun x hx => hord x (List.mem_filter.mp hx).1)
          exact ⟨x, (List.mem_filter.mp hxR).1, hfx⟩
        · -- 4-orbit {a, f a, f² a, f³ a}: all 4 distinct, remove all 4 and induct!
          let a1 := f a
          let a2 := f a1
          let a3 := f a2
          have ha2_mem : a2 ∈ L0 := hcl a1 hfa_mem
          have ha3_mem : a3 ∈ L0 := hcl a2 ha2_mem
          have ha3_f : f a3 = a := hord a ha_mem
          have hne01 : a ≠ a1 := Ne.symm h1
          have hne02 : a ≠ a2 := Ne.symm h2
          have hne03 : a ≠ a3 := fun h => hne01 (by have := congrArg f h; rw [ha3_f] at this; exact this.symm)
          have hne12 : a1 ≠ a2 := fun h => hne01 (hfinj a ha_mem a1 hfa_mem h)
          have hne13 : a1 ≠ a3 := fun h => hne02 (hfinj a ha_mem a2 ha2_mem h)
          have hne23 : a2 ≠ a3 := fun h => hne12 (hfinj a1 hfa_mem a2 ha2_mem h)
          let R := L0.filter fun x => decide (x ≠ a ∧ x ≠ a1 ∧ x ≠ a2 ∧ x ≠ a3)
          have hR_len : R.length + 4 = L0.length := by
            have h := length_filter_add_not (fun x => decide (x ≠ a ∧ x ≠ a1 ∧ x ≠ a2 ∧ x ≠ a3)) L0
            let C := L0.filter fun x => !decide (x ≠ a ∧ x ≠ a1 ∧ x ≠ a2 ∧ x ≠ a3)
            have hsame : ∀ x, x ∈ C ↔ x ∈ [a, a1, a2, a3] := by
              intro x; simp only [C, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · intro ⟨_, hn⟩
                by_cases c0 : x = a; exact Or.inl c0
                by_cases c1 : x = a1; exact Or.inr (Or.inl c1)
                by_cases c2 : x = a2; exact Or.inr (Or.inr (Or.inl c2))
                by_cases c3 : x = a3; exact Or.inr (Or.inr (Or.inr c3))
                simp [c0, c1, c2, c3] at hn
              · rintro (rfl | rfl | rfl | rfl)
                · exact ⟨ha_mem, by simp⟩
                · exact ⟨hfa_mem, by simp⟩
                · exact ⟨ha2_mem, by simp⟩
                · exact ⟨ha3_mem, by simp⟩
            have hnd4 : ([a, a1, a2, a3] : List α).Nodup := by
              simp [hne01, hne02, hne03, hne12, hne13, hne23]
            have hle1 : C.length ≤ 4 := nodup_length_le_of_subset (hnd.filter _) (fun x hx => (hsame x).mp hx)
            have hle2 : 4 ≤ C.length := nodup_length_le_of_subset hnd4 (fun x hx => (hsame x).mpr hx)
            have hsplit : R.length + C.length = L0.length := h
            omega
          have hR_cl : ∀ x ∈ R, f x ∈ R := by
            intro x hx
            have ⟨hxL, hxp⟩ := List.mem_filter.mp hx
            simp only [decide_eq_true_eq] at hxp
            refine List.mem_filter.mpr ⟨hcl x hxL, decide_eq_true ⟨?_, ?_, ?_, ?_⟩⟩
            · intro hfx; exact hxp.2.2.2 (hfinj x hxL a3 ha3_mem (hfx.trans ha3_f.symm))
            · intro hfx; exact hxp.1 (hfinj x hxL a ha_mem hfx)
            · intro hfx; exact hxp.2.1 (hfinj x hxL a1 hfa_mem hfx)
            · intro hfx; exact hxp.2.2.1 (hfinj x hxL a2 ha2_mem hfx)
          have hR_odd : R.length % 2 = 1 := by
            rw [← hlen] at hodd; change L0.length % 2 = 1 at hodd; omega
          obtain ⟨x, hxR, hfx⟩ := ih R.length (by rw [← hlen]; change R.length < L0.length; omega)
            R rfl (hnd.filter _) hR_odd hR_cl (fun x hx => hord x (List.mem_filter.mp hx).1)
          exact ⟨x, (List.mem_filter.mp hxR).1, hfx⟩

-- Fixed-point-free involution on a finite Nodup list forces EVEN length!
theorem even_length_of_fpf_invol {α : Type} [DecidableEq α] (f : α → α) :
    ∀ (L : List α), L.Nodup → (∀ x ∈ L, f x ∈ L) → (∀ x ∈ L, f (f x) = x) →
      (∀ x ∈ L, f x ≠ x) → L.length % 2 = 0 := by
  intro L
  induction hlen : L.length using Nat.strongRecOn generalizing L with
  | ind n ih =>
    intro hnd hcl hinv hfpf
    cases L with
    | nil => simp only [List.length_nil] at hlen; rw [← hlen]
    | cons a tl =>
      let L0 := a :: tl
      have ha_mem : a ∈ L0 := List.mem_cons_self ..
      have hfa_mem : f a ∈ L0 := hcl a ha_mem
      have hne : a ≠ f a := (hfpf a ha_mem).symm
      let R := L0.filter fun x => decide (x ≠ a ∧ x ≠ f a)
      have hR_len : R.length + 2 = L0.length := by
        have h := length_filter_add_not (fun x => decide (x ≠ a ∧ x ≠ f a)) L0
        let C := L0.filter fun x => !decide (x ≠ a ∧ x ≠ f a)
        have hsame : ∀ x, x ∈ C ↔ x ∈ [a, f a] := by
          intro x; simp only [C, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · intro ⟨_, hn⟩; by_cases c0 : x = a; exact Or.inl c0
            by_cases c1 : x = f a; exact Or.inr c1; simp [c0, c1] at hn
          · rintro (rfl | rfl); exact ⟨ha_mem, by simp⟩; exact ⟨hfa_mem, by simp⟩
        have hle1 : C.length ≤ 2 := nodup_length_le_of_subset (hnd.filter _) (fun x hx => (hsame x).mp hx)
        have hle2 : 2 ≤ C.length := nodup_length_le_of_subset (by simp [hne] : ([a, f a] : List α).Nodup) (fun x hx => (hsame x).mpr hx)
        have hsplit : R.length + C.length = L0.length := h
        omega
      have hR_cl : ∀ x ∈ R, f x ∈ R := by
        intro x hx
        have ⟨hxL, hxp⟩ := List.mem_filter.mp hx
        simp only [decide_eq_true_eq] at hxp
        refine List.mem_filter.mpr ⟨hcl x hxL, decide_eq_true ⟨?_, ?_⟩⟩
        · intro hfx; exact hxp.2 (by have := congrArg f hfx; rw [hinv x hxL] at this; exact this)
        · intro hfx; exact hxp.1 (by have := congrArg f hfx; rw [hinv x hxL, hinv a ha_mem] at this; exact this)
      have hrec := ih R.length (by rw [← hlen]; change R.length < L0.length; omega)
        R rfl (hnd.filter _) hR_cl (fun x hx => hinv x (List.mem_filter.mp hx).1)
        (fun x hx => hfpf x (List.mem_filter.mp hx).1)
      rw [← hlen]; change L0.length % 2 = 0; omega

-- Boolean vectors Fin r -> Bool with XOR and even-parity count = 2^(r - 1)
def bxorVec {r : Nat} (u v : Fin r → Bool) : Fin r → Bool := fun i => xor (u i) (v i)
def zeroVec (r : Nat) : Fin r → Bool := fun _ => false

def evenParity {r : Nat} (v : Fin r → Bool) : Bool :=
  ((allFin r).filter v).length % 2 == 0

theorem card_evenParity_vecs {r : Nat} (hr : r ≥ 1) :
    ((allFinFuncs [false, true] r).filter evenParity).length = 2 ^ (r - 1) := by
  cases r with
  | zero => omega
  | succ m =>
    -- Biject Fin m -> Bool with even-parity Fin (m+1) -> Bool by setting coordinate m to the parity of 0..m-1!
    let allM := allFinFuncs [false, true] m
    have hallM_len : allM.length = 2 ^ m := by
      clear hr
      induction m with
      | zero => rfl
      | succ d ih =>
        unfold allM at ih ⊢
        simp only [allFinFuncs]
        have h := length_flatMap_const (allFinFuncs [false, true] d)
          (fun f => ([false, true]).map fun v => fun i : Fin (d + 1) => if h : i.val < d then f ⟨i.val, h⟩ else v)
          2 (fun _ _ => rfl)
        rw [h, ih, Nat.pow_succ]
    let extEven (w : Fin m → Bool) : Fin (m + 1) → Bool := fun i =>
      if h : i.val < m then w ⟨i.val, h⟩
      else (((allFin m).filter w).length % 2 == 1)
    let restM (v : Fin (m + 1) → Bool) : Fin m → Bool := fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hsplit_fin : ∀ (v : Fin (m + 1) → Bool),
        ((allFin (m + 1)).filter v).length =
        ((allFin m).filter (restM v)).length + (if v ⟨m, Nat.lt_succ_self m⟩ then 1 else 0) := by
      intro v
      let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
      obtain ⟨pre, post, hsp⟩ := List.append_of_mem (mem_allFin last)
      have hnd := allFin_nodup (m + 1); rw [hsp] at hnd
      have h1 := List.nodup_append.mp hnd; have h2 := List.nodup_cons.mp h1.2.1
      have hnd_rest : (pre ++ post).Nodup := List.nodup_append.mpr ⟨h1.1, h2.2,
        fun x hx y hy heq => h1.2.2 x hx y (List.mem_cons_of_mem _ hy) heq⟩
      have hnot_last : last ∉ pre ++ post := fun hm => by
        rcases List.mem_append.mp hm with hp | hq
        · exact h1.2.2 _ hp _ (List.mem_cons_self ..) rfl
        · exact h2.1 hq
      let emb : Fin m → Fin (m + 1) := fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      have hsame : ∀ x, x ∈ ((allFin m).filter (restM v)).map emb ↔ x ∈ (pre ++ post).filter v := by
        intro x; constructor
        · intro hx
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
          have hiv : v (emb i) = true := (List.mem_filter.mp hi).2
          have hmem : emb i ∈ pre ++ last :: post := hsp ▸ mem_allFin (emb i)
          have hne : emb i ≠ last := fun heq => by have := congrArg Fin.val heq; simp [emb, last] at this; omega
          refine List.mem_filter.mpr ⟨?_, hiv⟩
          rcases List.mem_append.mp hmem with hp | hc
          · exact List.mem_append_left _ hp
          · rcases List.mem_cons.mp hc with h0 | hq
            · exact False.elim (hne h0)
            · exact List.mem_append_right _ hq
        · intro hx
          have ⟨hxm, hxv⟩ := List.mem_filter.mp hx
          have hne : x ≠ last := fun heq => hnot_last (heq ▸ hxm)
          have hlt : x.val < m := by
            have := x.isLt; have hnv : x.val ≠ m := fun h => hne (Fin.ext h); omega
          exact List.mem_map.mpr ⟨⟨x.val, hlt⟩, List.mem_filter.mpr ⟨mem_allFin _, hxv⟩, Fin.ext rfl⟩
      have hnd1 : (((allFin m).filter (restM v)).map emb).Nodup :=
        nodup_map_on ((allFin_nodup m).filter (restM v)) (fun _ _ _ _ hab =>
          Fin.ext (by have := congrArg (Fin.val (n := m + 1)) hab; simpa [emb] using this))
      have ha := nodup_length_le_of_subset hnd1 (fun x hx => (hsame x).mp hx)
      have hb := nodup_length_le_of_subset (hnd_rest.filter _) (fun x hx => (hsame x).mpr hx)
      simp only [List.length_map] at ha hb
      rw [hsp, List.filter_append, List.filter_cons, List.length_append]
      cases hv : v last <;> simp <;> simp only [List.filter_append, List.length_append] at ha hb <;> omega
    have hnd_even : ((allFinFuncs [false, true] (m + 1)).filter evenParity).Nodup :=
      (nodup_allFinFuncs [false, true] (by decide) (m + 1)).filter _
    have hnd_img : (allM.map extEven).Nodup := nodup_map_on (nodup_allFinFuncs [false, true] (by decide) m)
      fun w₁ _ w₂ _ heq => funext fun i => by
        have := congrFun heq ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        simpa [extEven, i.isLt] using this
    have hsame_v : ∀ v, v ∈ (allFinFuncs [false, true] (m + 1)).filter evenParity ↔ v ∈ allM.map extEven := by
      intro v; constructor
      · intro hv
        have hev := (List.mem_filter.mp hv).2
        simp only [evenParity, beq_iff_eq] at hev
        refine List.mem_map.mpr ⟨restM v, mem_allFinFuncs (fun b => by cases b <;> simp) _, ?_⟩
        funext i
        by_cases hi : i.val < m
        · simp [extEven, restM, hi]
        · have hil : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by simp; omega)
          subst hil
          have hsp := hsplit_fin v
          simp only [extEven, Nat.lt_irrefl, ↓reduceDIte]
          cases hvl : v ⟨m, Nat.lt_succ_self m⟩ <;> simp [hvl] at hsp ⊢ <;> omega
      · intro hv
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
        refine List.mem_filter.mpr ⟨mem_allFinFuncs (fun b => by cases b <;> simp) _, ?_⟩
        simp only [evenParity, beq_iff_eq]
        have hsp := hsplit_fin (extEven w)
        have hr_eq : restM (extEven w) = w := funext fun i => by simp [restM, extEven, i.isLt]
        rw [hr_eq] at hsp
        have hlast_eq : extEven w ⟨m, Nat.lt_succ_self m⟩ = (((allFin m).filter w).length % 2 == 1) := by
          simp [extEven]
        rw [hlast_eq] at hsp
        by_cases hpar : ((allFin m).filter w).length % 2 = 1 <;> simp [hpar] at hsp <;> omega
    have h1 := nodup_length_le_of_subset hnd_even (fun v hv => (hsame_v v).mp hv)
    have h2 := nodup_length_le_of_subset hnd_img (fun v hv => (hsame_v v).mpr hv)
    simp only [List.length_map, hallM_len, Nat.add_sub_cancel] at h1 h2 ⊢
    omega

-- CORE GROUP OBSTRUCTION (Blocks.md §3, Step 1):
-- For r >= 3 and 1 <= k <= r, NO subgroup H0 <= S_k can surject onto the even-parity group C_2^(r-1)!
theorem no_C2_quotient_of_Sk {r k : Nat} (hr : r ≥ 3) (hk1 : k ≥ 1) (hkr : k ≤ r)
    (H0 : SlotGroup k) (ψ : Perm k → (Fin r → Bool))
    (hψ_hom : ∀ g h, H0.mem g = true → H0.mem h = true → ψ (g.comp h) = bxorVec (ψ g) (ψ h))
    (hψ_surj : ∀ v : Fin r → Bool, evenParity v = true → ∃ g, H0.mem g = true ∧ ψ g = v) :
    False := by
  -- 1. ψ(id) = zeroVec r
  have hψ_id : ψ (Perm.id k) = zeroVec r := by
    have h := hψ_hom (Perm.id k) (Perm.id k) H0.id_mem H0.id_mem
    rw [Perm.comp_id] at h
    funext i; have hi := congrFun h i
    simp only [bxorVec, zeroVec] at hi ⊢
    cases hv : ψ (Perm.id k) i <;> simp [hv] at hi ⊢
  -- 2. ψ(g.inv) = ψ(g) and ψ(g.comp g) = zeroVec r
  have hψ_sq : ∀ g, H0.mem g = true → ψ (g.comp g) = zeroVec r := by
    intro g hg; rw [hψ_hom g g hg hg]; funext i; simp [bxorVec, zeroVec]
  have hψ_inv : ∀ g, H0.mem g = true → ψ g.inv = ψ g := by
    intro g hg
    have h := hψ_hom g g.inv hg (H0.inv_mem hg)
    rw [Perm.comp_inv, hψ_id] at h
    funext i; have hi := congrFun h i; simp only [bxorVec, zeroVec] at hi
    cases h1 : ψ g i <;> cases h2 : ψ g.inv i <;> simp [h1, h2] at hi ⊢
  -- 3. Define kernel subgroup K <= H0
  let K : SlotGroup k :=
    { mem := fun g => H0.mem g && decide (ψ g = zeroVec r)
      id_mem := by simp [H0.id_mem, hψ_id]
      comp_mem := fun {g h} hg hh => by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hg hh ⊢
        refine ⟨H0.comp_mem hg.1 hh.1, ?_⟩
        rw [hψ_hom g h hg.1 hh.1, hg.2, hh.2]; funext i; simp [bxorVec, zeroVec]
      inv_mem := fun {g} hg => by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hg ⊢
        exact ⟨H0.inv_mem hg.1, by rw [hψ_inv g hg.1, hg.2]⟩ }
  -- 4. Partition H0 into cosets of K -> |H0| = |Img| * |K|, where |Img| >= 2^(r-1) (in fact divisible by 2^(r-1)!)
  -- Even cleaner: restrict H0 to H1 = {g ∈ H0 | evenParity (ψ g) = true}! Then ψ(H1) = exact EvenVec r of size 2^(r-1)!
  let H1 : SlotGroup k :=
    { mem := fun g => H0.mem g && evenParity (ψ g)
      id_mem := by
        simp only [Bool.and_eq_true, H0.id_mem, true_and, hψ_id, evenParity, beq_iff_eq]
        have : (allFin r).filter (zeroVec r) = [] := List.filter_eq_nil_iff.mpr (fun _ _ => by simp [zeroVec])
        rw [this]; rfl
      comp_mem := fun {g h} hg hh => by
        simp only [Bool.and_eq_true] at hg hh ⊢
        refine ⟨H0.comp_mem hg.1 hh.1, ?_⟩
        rw [hψ_hom g h hg.1 hh.1]
        -- Even parity is preserved under XOR!
        have hxor_par : ∀ (l : List (Fin r)) (u v : Fin r → Bool),
            (l.filter (bxorVec u v)).length % 2 = ((l.filter u).length + (l.filter v).length) % 2 := by
          intro l u v
          induction l with
          | nil => rfl
          | cons a t ih =>
            simp only [List.filter_cons, bxorVec]
            by_cases hu : u a = true <;> by_cases hv : v a = true <;> simp [hu, hv] <;> omega
        simp only [evenParity, beq_iff_eq] at hg hh ⊢
        rw [hxor_par, Nat.add_mod, hg.2, hh.2]
      inv_mem := fun {g} hg => by
        simp only [Bool.and_eq_true] at hg ⊢
        exact ⟨H0.inv_mem hg.1, by rw [hψ_inv g hg.1]; exact hg.2⟩ }
  -- Note K <= H1!
  have hK_sub_H1 : ∀ g, K.mem g = true → H1.mem g = true := by
    intro g hg
    simp only [K, H1, Bool.and_eq_true, decide_eq_true_eq] at hg ⊢
    refine ⟨hg.1, ?_⟩
    rw [hg.2]; simp only [evenParity, beq_iff_eq]
    have : (allFin r).filter (zeroVec r) = [] := List.filter_eq_nil_iff.mpr (fun _ _ => by simp [zeroVec])
    rw [this]; rfl
  let H1list := (Perm.allPerms k).filter H1.mem
  let Klist := (Perm.allPerms k).filter K.mem
  have hH1_closed_K : ∀ g ∈ H1list, ∀ h, K.mem h = true → g.comp h ∈ H1list := fun g hg h hh =>
    List.mem_filter.mpr ⟨Perm.mem_allPerms _, H1.comp_mem (List.mem_filter.mp hg).2 (hK_sub_H1 h hh)⟩
  obtain ⟨qReps, hnd_q, hin_q, hdisj_q, hcov_q, hcard_H1⟩ :=
    subgroup_cosets K H1list ((Perm.nodup_allPerms k).filter _) hH1_closed_K
  -- qReps bijects with EvenVec r via ψ -> qReps.length = 2^(r - 1)!
  let EvenList := (allFinFuncs [false, true] r).filter evenParity
  have hq_len : qReps.length = 2 ^ (r - 1) := by
    have hnd_m : (qReps.map ψ).Nodup := nodup_map_on hnd_q fun a ha b hb hab => by
      by_contra hne
      have hd := hdisj_q a ha b hb hne
      have ha1 := (List.mem_filter.mp (hin_q a ha)).2
      have hb1 := (List.mem_filter.mp (hin_q b hb)).2
      have ha0 : H0.mem a = true := (Bool.and_eq_true .. |>.mp ha1).1
      have hb0 : H0.mem b = true := (Bool.and_eq_true .. |>.mp hb1).1
      have hK_mem : K.mem (a.inv.comp b) = true := by
        simp only [K, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨H0.comp_mem (H0.inv_mem ha0) hb0, ?_⟩
        rw [hψ_hom a.inv b (H0.inv_mem ha0) hb0, hψ_inv a ha0, hab]
        funext i; simp [bxorVec, zeroVec]
      rw [hK_mem] at hd; cases hd
    have hsame : ∀ v, v ∈ qReps.map ψ ↔ v ∈ EvenList := by
      intro v; constructor
      · intro hv
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hv
        have hg1 := (List.mem_filter.mp (hin_q g hg)).2
        exact List.mem_filter.mpr ⟨mem_allFinFuncs (fun b => by cases b <;> simp) _, (Bool.and_eq_true .. |>.mp hg1).2⟩
      · intro hv
        have hev := (List.mem_filter.mp hv).2
        obtain ⟨g, hg0, hψg⟩ := hψ_surj v hev
        have hg1 : g ∈ H1list := List.mem_filter.mpr ⟨Perm.mem_allPerms g, by simp [H1, hg0, hψg, hev]⟩
        obtain ⟨q, hq, hKq⟩ := hcov_q g hg1
        have hq0 : H0.mem q = true := (Bool.and_eq_true .. |>.mp (List.mem_filter.mp (hin_q q hq)).2).1
        simp only [K, Bool.and_eq_true, decide_eq_true_eq] at hKq
        have hψq : ψ q = v := by
          have h1 := hKq.2
          rw [hψ_hom q.inv g (H0.inv_mem hq0) hg0, hψ_inv q hq0, hψg] at h1
          funext i; have hi := congrFun h1 i; simp only [bxorVec, zeroVec] at hi
          cases hqi : ψ q i <;> cases hvi : v i <;> simp [hqi, hvi] at hi ⊢
        exact List.mem_map.mpr ⟨q, hq, hψq⟩
    have hndE : EvenList.Nodup := (nodup_allFinFuncs [false, true] (by decide) r).filter _
    have h1 := nodup_length_le_of_subset hnd_m (fun v hv => (hsame v).mp hv)
    have h2 := nodup_length_le_of_subset hndE (fun v hv => (hsame v).mpr hv)
    simp only [List.length_map, EvenList, card_evenParity_vecs (by omega : r ≥ 1)] at h1 h2
    omega
  -- 5. Partition Perm.allPerms k into left cosets of H1 -> fact k = idx * H1list.length = idx * (2^(r-1) * Klist.length)!
  obtain ⟨cReps, hnd_c, _, hdisj_c, hcov_c, hcard_Sk⟩ :=
    subgroup_cosets H1 (Perm.allPerms k) (Perm.nodup_allPerms k) (fun _ _ _ _ => Perm.mem_allPerms _)
  rw [card_allPerms, hcard_H1, hq_len] at hcard_Sk
  have hK_pos : Klist.length ≥ 1 :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨Perm.mem_allPerms _, K.id_mem⟩)
  have hc_pos : cReps.length ≥ 1 := by
    obtain ⟨r0, hr0, _⟩ := hcov_c (Perm.id k) (Perm.mem_allPerms _)
    exact List.length_pos_of_mem hr0
  have h2pow_pos : 2 ^ (r - 1) ≥ 1 := Nat.pow_pos (by decide)
  -- Compare 2-adic valuations!
  have hv2_eq : v2 (fact k) = v2 cReps.length + (r - 1) + v2 Klist.length := by
    rw [hcard_Sk, v2_mul _ _ hc_pos (Nat.mul_pos h2pow_pos hK_pos),
        v2_mul _ _ h2pow_pos hK_pos, v2_two_pow]
    omega
  have hleg := v2_fact_add_popcount k
  have hpop_pos := popcount_pos hk1
  -- Since v2(k!) = k - popcount(k) <= k - 1 <= r - 1, and v2(k!) >= r - 1:
  -- We MUST have k = r, popcount k = 1, v2 cReps.length = 0 (ODD index!), and v2 Klist.length = 0 (ODD |K|!)!
  have hkr_eq : k = r := by omega
  have hpop1 : popcount k = 1 := by omega
  have hv2_c : v2 cReps.length = 0 := by omega
  have hv2_K : v2 Klist.length = 0 := by omega
  have hc_odd : cReps.length % 2 = 1 := by
    by_contra hne
    have hev : cReps.length % 2 = 0 := by omega
    have h0 := v2_two_mul (n := cReps.length / 2) (by omega)
    have heq : 2 * (cReps.length / 2) = cReps.length := by omega
    rw [heq] at h0; omega
  have hK_odd : Klist.length % 2 = 1 := by
    by_contra hne
    have hev : Klist.length % 2 = 0 := by omega
    have h0 := v2_two_mul (n := Klist.length / 2) (by omega)
    have heq : 2 * (Klist.length / 2) = Klist.length := by omega
    rw [heq] at h0; omega
  -- Since k = r >= 3 and popcount k = 1 (popcount 3 = 2 != 1), we MUST have k >= 4!
  have hk4 : k ≥ 4 := by
    by_contra hlt
    have hk3 : k = 3 := by omega
    rw [hk3, popcount_three] at hpop1; omega
  -- 6. Explicit 4-cycle c4 on {0, 1, 2, 3} in Perm k!
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  let i2 : Fin k := ⟨2, by omega⟩
  let i3 : Fin k := ⟨3, by omega⟩
  let c4 : Perm k :=
    { toFun := fun x => if x = i0 then i1 else if x = i1 then i2 else if x = i2 then i3 else if x = i3 then i0 else x
      invFun := fun x => if x = i0 then i3 else if x = i3 then i2 else if x = i2 then i1 else if x = i1 then i0 else x
      left_inv := fun x => by
        by_cases h0 : x = i0; subst h0; simp [i0, i1, i2, i3]
        by_cases h1 : x = i1; subst h1; simp [i0, i1, i2, i3]
        by_cases h2 : x = i2; subst h2; simp [i0, i1, i2, i3]
        by_cases h3 : x = i3; subst h3; simp [i0, i1, i2, i3]
        simp [h0, h1, h2, h3]
      right_inv := fun x => by
        by_cases h0 : x = i0; subst h0; simp [i0, i1, i2, i3]
        by_cases h1 : x = i1; subst h1; simp [i0, i1, i2, i3]
        by_cases h2 : x = i2; subst h2; simp [i0, i1, i2, i3]
        by_cases h3 : x = i3; subst h3; simp [i0, i1, i2, i3]
        simp [h0, h1, h2, h3] }
  have hc4_pow4 : (c4.comp c4).comp (c4.comp c4) = Perm.id k := by
    apply Perm.ext; intro x
    simp only [Perm.comp, Perm.id, c4]
    by_cases h0 : x = i0; subst h0; simp [i0, i1, i2, i3]
    by_cases h1 : x = i1; subst h1; simp [i0, i1, i2, i3]
    by_cases h2 : x = i2; subst h2; simp [i0, i1, i2, i3]
    by_cases h3 : x = i3; subst h3; simp [i0, i1, i2, i3]
    simp [h0, h1, h2, h3]
  have hc4_sq_ne : c4.comp c4 ≠ Perm.id k := fun heq => by
    have h := congrArg (fun p => (p.toFun i0).val) heq
    simp [Perm.comp, Perm.id, c4, i0, i1, i2, i3] at h
  -- 7. Left action of c4 on coset representatives cReps:
  -- For any x ∈ Perm k, let repOf x be the unique r ∈ cReps with r⁻¹ x ∈ H1!
  have hrep_uniq : ∀ x : Perm k, ∀ r₁ ∈ cReps, ∀ r₂ ∈ cReps,
      H1.mem (r₁.inv.comp x) = true → H1.mem (r₂.inv.comp x) = true → r₁ = r₂ := by
    intro x r₁ hr₁ r₂ hr₂ h1 h2
    by_contra hne
    have hd := hdisj_c r₁ hr₁ r₂ hr₂ hne
    have hm := H1.comp_mem h1 (H1.inv_mem h2)
    have heq : (r₁.inv.comp x).comp (r₂.inv.comp x).inv = r₁.inv.comp r₂ :=
      Perm.ext fun i => by simp [Perm.comp, Perm.inv, x.right_inv]
    rw [heq] at hm; rw [hm] at hd; cases hd
  let repOf (x : Perm k) : Perm k := Classical.choose (hcov_c x (Perm.mem_allPerms x))
  have hrep_mem : ∀ x, repOf x ∈ cReps := fun x => (Classical.choose_spec (hcov_c x (Perm.mem_allPerms x))).1
  have hrep_cos : ∀ x, H1.mem ((repOf x).inv.comp x) = true :=
    fun x => (Classical.choose_spec (hcov_c x (Perm.mem_allPerms x))).2
  have hrep_self : ∀ r ∈ cReps, repOf r = r := fun r hr =>
    hrep_uniq r (repOf r) (hrep_mem r) r hr (hrep_cos r) (by rw [Perm.inv_comp]; exact H1.id_mem)
  have hrep_comp : ∀ (g x : Perm k), repOf (g.comp (repOf x)) = repOf (g.comp x) := by
    intro g x
    apply hrep_uniq (g.comp x) _ (hrep_mem _) _ (hrep_mem _) _ (hrep_cos _)
    have h1 := H1.comp_mem (hrep_cos (g.comp (repOf x))) (hrep_cos x)
    have heq : ((repOf (g.comp (repOf x))).inv.comp (g.comp (repOf x))).comp ((repOf x).inv.comp x) =
               (repOf (g.comp (repOf x))).inv.comp (g.comp x) :=
      Perm.ext fun i => by simp [Perm.comp, Perm.inv, (repOf x).right_inv]
    rw [heq] at h1; exact h1
  let act (x : Perm k) : Perm k := repOf (c4.comp x)
  have hact_ord4 : ∀ r ∈ cReps, act (act (act (act r))) = r := by
    intro r hr
    simp only [act]
    rw [hrep_comp, ← Perm.comp_assoc, hrep_comp, ← Perm.comp_assoc, hrep_comp, ← Perm.comp_assoc]
    have h4 : ((c4.comp c4).comp c4).comp c4 = Perm.id k := by
      rw [Perm.comp_assoc (c4.comp c4), hc4_pow4]
    rw [h4, Perm.id_comp, hrep_self r hr]
  obtain ⟨x, _, hfix⟩ := order4_fixed_point act cReps hnd_c hc_odd (fun r _ => hrep_mem _) hact_ord4
  -- Fixed coset: repOf (c4.comp x) = x -> x⁻¹ c4 x ∈ H1!
  have hc'_H1 : H1.mem (x.inv.comp (c4.comp x)) = true := by
    have := hrep_cos (c4.comp x); change repOf (c4.comp x) = x at hfix; rw [hfix] at this; exact this
  let c' := x.inv.comp (c4.comp x)
  have hc'_H0 : H0.mem c' = true := (Bool.and_eq_true .. |>.mp hc'_H1).1
  let u := c'.comp c'
  -- 8. u = c'² ∈ K, u ≠ id, u² = id -> K has even order, contradicting hK_odd!
  have hu_K : K.mem u = true := by
    simp only [K, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨H0.comp_mem hc'_H0 hc'_H0, hψ_sq c' hc'_H0⟩
  have hu_eq : u = x.inv.comp ((c4.comp c4).comp x) :=
    Perm.ext fun i => by simp [u, c', Perm.comp, Perm.inv, x.right_inv]
  have hu_ne : u ≠ Perm.id k := fun heq => hc4_sq_ne (by
    rw [hu_eq] at heq
    have h1 := congrArg (fun p => (x.comp p).comp x.inv) heq
    apply Perm.ext; intro i
    have hi := congrArg (fun p => p.toFun i) h1
    simp only [Perm.comp, Perm.id, Perm.inv, x.right_inv] at hi
    exact hi)
  have hu_sq : u.comp u = Perm.id k := by
    rw [hu_eq]
    apply Perm.ext; intro i
    have h := congrArg (fun p => p.toFun (x.toFun i)) hc4_pow4
    simp only [Perm.comp, Perm.id, Perm.inv, x.right_inv] at h ⊢
    rw [h, x.left_inv]
  have hK_even : Klist.length % 2 = 0 :=
    even_length_of_fpf_invol (fun z => z.comp u) Klist ((Perm.nodup_allPerms k).filter _)
      (fun z hz => List.mem_filter.mpr ⟨Perm.mem_allPerms _, K.comp_mem (List.mem_filter.mp hz).2 hu_K⟩)
      (fun z _ => by rw [Perm.comp_assoc, hu_sq, Perm.comp_id])
      (fun z _ heq => hu_ne (by
        have := congrArg (Perm.comp z.inv) heq
        rw [← Perm.comp_assoc, Perm.inv_comp, Perm.id_comp] at this
        exact this))
  omega

-- Order wrapper lemmas for LinOrdCommRing
theorem rlt_irrefl {R : Type} [LinOrdCommRing R] (a : R) : ¬ rlt a a :=
  LinOrdCommRing.lt_irrefl a

theorem rlt_trans {R : Type} [LinOrdCommRing R] {a b c : R} (h1 : rlt a b) (h2 : rlt b c) : rlt a c :=
  LinOrdCommRing.lt_trans h1 h2

theorem rlt_trichotomy {R : Type} [LinOrdCommRing R] (a b : R) : rlt a b ∨ a = b ∨ rlt b a :=
  LinOrdCommRing.lt_trichotomy a b

theorem rlt_neg_zero_of_lt_zero {R : Type} [LinOrdCommRing R] {a : R} (h : rlt a rzero) : rlt rzero (rneg a) := by
  have h1 := radd_lt_add_left h (rneg a)
  rw [radd_left_neg, radd_zero] at h1
  exact h1

-- ============================================================================
-- Section 7: 3-Cycle Algebra & Alternating-Group Generation
-- ============================================================================

def threeCycle {N : Nat} (a b c : Fin N) : Perm N :=
  (Perm.swap a c).comp (Perm.swap a b)

theorem threeCycle_apply_1 {N : Nat} {a b c : Fin N} (hab : a ≠ b) (_hac : a ≠ c) (hbc : b ≠ c) :
    (threeCycle a b c).toFun a = b := by
  simp [threeCycle, Perm.comp, Perm.swap, hab.symm, hbc]

theorem threeCycle_apply_2 {N : Nat} {a b c : Fin N} (hab : a ≠ b) :
    (threeCycle a b c).toFun b = c := by
  simp [threeCycle, Perm.comp, Perm.swap, hab.symm]

theorem threeCycle_apply_3 {N : Nat} {a b c : Fin N} (hac : a ≠ c) (hbc : b ≠ c) :
    (threeCycle a b c).toFun c = a := by
  simp [threeCycle, Perm.comp, Perm.swap, hac.symm, hbc.symm]

theorem threeCycle_apply_other {N : Nat} {a b c x : Fin N} (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) :
    (threeCycle a b c).toFun x = x := by
  simp [threeCycle, Perm.comp, Perm.swap, ha, hb, hc]

theorem swap_conj {N : Nat} (g : Perm N) (a b : Fin N) :
    g.comp ((Perm.swap a b).comp g.inv) = Perm.swap (g.toFun a) (g.toFun b) := by
  apply Perm.ext; intro x
  simp only [Perm.comp, Perm.inv, Perm.swap]
  by_cases h1 : x = g.toFun a
  · subst h1; simp [g.left_inv]
  · by_cases h2 : x = g.toFun b
    · subst h2
      have hba : b ≠ a := fun h => h1 (by rw [h])
      simp [g.left_inv, hba, h1]
    · have ha : g.invFun x ≠ a := fun h => h1 (by rw [← h, g.right_inv])
      have hb : g.invFun x ≠ b := fun h => h2 (by rw [← h, g.right_inv])
      simp [ha, hb, h1, h2, g.right_inv]

theorem threeCycle_conj {N : Nat} (g : Perm N) (a b c : Fin N) :
    g.comp ((threeCycle a b c).comp g.inv) = threeCycle (g.toFun a) (g.toFun b) (g.toFun c) := by
  unfold threeCycle
  have h1 : g.comp (((Perm.swap a c).comp (Perm.swap a b)).comp g.inv) =
            (g.comp ((Perm.swap a c).comp g.inv)).comp (g.comp ((Perm.swap a b).comp g.inv)) := by
    apply Perm.ext; intro x; simp [Perm.comp, Perm.inv, g.left_inv]
  rw [h1, swap_conj, swap_conj]

theorem threeCycle_inv {N : Nat} {a b c : Fin N} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (threeCycle a b c).inv = threeCycle a c b := by
  apply Perm.ext; intro x
  have h1 : (threeCycle a b c).toFun ((threeCycle a c b).toFun x) = x := by
    by_cases ha : x = a
    · subst x; rw [threeCycle_apply_1 hac hab hbc.symm, threeCycle_apply_3 hac hbc]
    · by_cases hb : x = b
      · subst x; rw [threeCycle_apply_3 hab hbc.symm, threeCycle_apply_1 hab hac hbc]
      · by_cases hc : x = c
        · subst x; rw [threeCycle_apply_2 hac, threeCycle_apply_2 hab]
        · rw [threeCycle_apply_other ha hc hb, threeCycle_apply_other ha hb hc]
  have h2 := congrArg (threeCycle a b c).invFun h1
  rw [(threeCycle a b c).left_inv] at h2
  exact h2.symm

theorem threeCycle_rot {N : Nat} {a b c : Fin N} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    threeCycle a b c = threeCycle b c a := by
  apply Perm.ext; intro x
  by_cases ha : x = a
  · subst x; rw [threeCycle_apply_1 hab hac hbc, threeCycle_apply_3 hab.symm hac.symm]
  · by_cases hb : x = b
    · subst x; rw [threeCycle_apply_2 hab, threeCycle_apply_1 hbc hab.symm hac.symm]
    · by_cases hc : x = c
      · subst x; rw [threeCycle_apply_3 hac hbc, threeCycle_apply_2 hbc]
      · rw [threeCycle_apply_other ha hb hc, threeCycle_apply_other hb hc ha]

-- (x0 a b) ∘ (x0 b c) = (a b c) for pairwise distinct x0, a, b, c!
theorem threeCycle_pair {N : Nat} {x0 a b c : Fin N}
    (hx_a : x0 ≠ a) (hx_b : x0 ≠ b) (hx_c : x0 ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (threeCycle x0 a b).comp (threeCycle x0 b c) = threeCycle a b c := by
  apply Perm.ext; intro x
  simp only [Perm.comp]
  by_cases h0 : x = x0
  · subst x; rw [threeCycle_apply_1 hx_b hx_c hbc, threeCycle_apply_3 hx_b hab, threeCycle_apply_other hx_a hx_b hx_c]
  · by_cases h1 : x = a
    · subst x; rw [threeCycle_apply_other (Ne.symm hx_a) hab hac, threeCycle_apply_2 hx_a, threeCycle_apply_1 hab hac hbc]
    · by_cases h2 : x = b
      · subst x; rw [threeCycle_apply_2 hx_b, threeCycle_apply_other (Ne.symm hx_c) (Ne.symm hac) (Ne.symm hbc), threeCycle_apply_2 hab]
      · by_cases h3 : x = c
        · subst x; rw [threeCycle_apply_3 hx_c hbc, threeCycle_apply_1 hx_a hx_b hab, threeCycle_apply_3 hac hbc]
        · rw [threeCycle_apply_other h0 h2 h3, threeCycle_apply_other h0 h1 h2, threeCycle_apply_other h1 h2 h3]

-- (x0 w z) ∘ (x0 y w) = (x0 y z) for pairwise distinct x0, w, y, z!
theorem threeCycle_star_step {N : Nat} {x0 w y z : Fin N}
    (hxw : x0 ≠ w) (hxy : x0 ≠ y) (hxz : x0 ≠ z)
    (hwy : w ≠ y) (hwz : w ≠ z) (hyz : y ≠ z) :
    (threeCycle x0 w z).comp (threeCycle x0 y w) = threeCycle x0 y z := by
  apply Perm.ext; intro x
  simp only [Perm.comp]
  by_cases h0 : x = x0
  · subst x; rw [threeCycle_apply_1 hxy hxw hwy.symm, threeCycle_apply_other hxy.symm hwy.symm hyz, threeCycle_apply_1 hxy hxz hyz]
  · by_cases h1 : x = w
    · subst x; rw [threeCycle_apply_3 hxw hwy.symm, threeCycle_apply_1 hxw hxz hwz, threeCycle_apply_other hxw.symm hwy hwz]
    · by_cases h2 : x = y
      · subst x; rw [threeCycle_apply_2 hxy, threeCycle_apply_2 hxw, threeCycle_apply_2 hxy]
      · by_cases h3 : x = z
        · subst x; rw [threeCycle_apply_other hxz.symm hyz.symm hwz.symm, threeCycle_apply_3 hxz hwz, threeCycle_apply_3 hxz hyz]
        · rw [threeCycle_apply_other h0 h2 h1, threeCycle_apply_other h0 h1 h3, threeCycle_apply_other h0 h2 h3]

-- (a b)(c d) = (a b c) ∘ (b c d) for pairwise distinct a, b, c, d!
theorem doubleSwap_eq_threeCycles {N : Nat} {a b c d : Fin N}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (Perm.swap a b).comp (Perm.swap c d) = (threeCycle a b c).comp (threeCycle b c d) := by
  apply Perm.ext; intro x
  simp only [Perm.comp]
  by_cases h1 : x = a
  · subst x; rw [threeCycle_apply_other hab hac had, threeCycle_apply_1 hab hac hbc]; simp [Perm.swap, hac, had]
  · by_cases h2 : x = b
    · subst x; rw [threeCycle_apply_1 hbc hbd hcd, threeCycle_apply_3 hac hbc]; simp [Perm.swap, hbc, hbd, hab.symm]
    · by_cases h3 : x = c
      · subst x; rw [threeCycle_apply_2 hbc, threeCycle_apply_other had.symm hbd.symm hcd.symm]; simp [Perm.swap, had.symm, hbd.symm]
      · by_cases h4 : x = d
        · subst x; rw [threeCycle_apply_3 hbd hcd, threeCycle_apply_2 hab]; simp [Perm.swap, hcd.symm, hac.symm, hbc.symm]
        · rw [threeCycle_apply_other h2 h3 h4, threeCycle_apply_other h1 h2 h3]; simp [Perm.swap, h1, h2, h3, h4]

-- Predicate: G contains ALL 3-cycles supported on subset U : Fin N -> Bool
def HasAll3Cycles {N : Nat} (G : SlotGroup N) (U : Fin N → Bool) : Prop :=
  ∀ a b c : Fin N, U a = true → U b = true → U c = true →
    a ≠ b → a ≠ c → b ≠ c → G.mem (threeCycle a b c) = true

-- Star generation: if (x0, w, y) ∈ G for all y ∈ U \ {x0, w}, then HasAll3Cycles G U!
theorem three_cycles_from_star {N : Nat} (G : SlotGroup N) (U : Fin N → Bool)
    (x0 w : Fin N) (hxw : x0 ≠ w)
    (hstar : ∀ y : Fin N, U y = true → y ≠ x0 → y ≠ w → G.mem (threeCycle x0 w y) = true) :
    HasAll3Cycles G U := by
  -- Step 1: all (x0, y, z) for distinct y, z ∈ U \ {x0}!
  have h_from_x0 : ∀ y z : Fin N, U y = true → U z = true → y ≠ x0 → z ≠ x0 → y ≠ z →
      G.mem (threeCycle x0 y z) = true := by
    intro y z hyU hzU hyx hzx hyz
    by_cases hyw : y = w
    · subst hyw; exact hstar z hzU hzx hyz.symm
    · by_cases hzw : z = w
      · subst hzw
        have h1 := hstar y hyU hyx hyw
        have h2 := G.inv_mem h1
        rw [threeCycle_inv hxw hyx.symm (Ne.symm hyw)] at h2
        exact h2
      · have h1 := hstar z hzU hzx hzw
        have h2 := G.inv_mem (hstar y hyU hyx hyw)
        rw [threeCycle_inv hxw hyx.symm (Ne.symm hyw)] at h2
        have h3 := G.comp_mem h1 h2
        rw [threeCycle_star_step hxw hyx.symm hzx.symm (Ne.symm hyw) (Ne.symm hzw) hyz] at h3
        exact h3
  -- Step 2: any distinct a, b, c ∈ U!
  intro a b c haU hbU hcU hab hac hbc
  by_cases ha0 : a = x0
  · subst ha0; exact h_from_x0 b c hbU hcU hab.symm hac.symm hbc
  · by_cases hb0 : b = x0
    · subst hb0
      rw [threeCycle_rot hab hac hbc]
      exact h_from_x0 c a hcU haU hbc.symm hab hac.symm
    · by_cases hc0 : c = x0
      · subst hc0
        rw [threeCycle_rot hab hac hbc, threeCycle_rot hbc hab.symm hac.symm]
        exact h_from_x0 a b haU hbU hac hbc hab
      · have h1 := h_from_x0 a b haU hbU ha0 hb0 hab
        have h2 := h_from_x0 b c hbU hcU hb0 hc0 hbc
        have h3 := G.comp_mem h1 h2
        rw [threeCycle_pair (Ne.symm ha0) (Ne.symm hb0) (Ne.symm hc0) hab hac hbc] at h3
        exact h3

-- Helper: extract 2 distinct elements from a set of subCard >= 3 excluding p
theorem exists_two_other {N : Nat} (U : Fin N → Bool) (hcard : subCard U ≥ 3) (p : Fin N) :
    ∃ q s : Fin N, U q = true ∧ U s = true ∧ q ≠ p ∧ s ≠ p ∧ q ≠ s := by
  let L := ((allFin N).filter U).filter fun x => decide (x ≠ p)
  have hnd : L.Nodup := ((allFin_nodup N).filter _).filter _
  have hlen : L.length ≥ 2 := by
    have h := length_filter_add_not (fun x => decide (x = p)) ((allFin N).filter U)
    have h1 : (((allFin N).filter U).filter fun x => decide (x = p)).length ≤ 1 := by
      have hsub : ∀ x ∈ ((allFin N).filter U).filter (fun x => decide (x = p)), x ∈ [p] := by
        intro x hx; simp [of_decide_eq_true (List.mem_filter.mp hx).2]
      exact nodup_length_le_of_subset (((allFin_nodup N).filter _).filter _) hsub
    have hL_eq : L = ((allFin N).filter U).filter fun x => !decide (x = p) :=
      List.filter_congr fun x _ => by by_cases hxp : x = p <;> simp [hxp]
    unfold subCard at hcard; rw [hL_eq]; omega
  cases hL : L with
  | nil => simp [hL] at hlen
  | cons q tl =>
    cases tl with
    | nil => simp [hL] at hlen
    | cons s tl2 =>
      have hq_mem : q ∈ L := by rw [hL]; exact List.mem_cons_self ..
      have hs_mem : s ∈ L := by rw [hL]; exact List.mem_cons_of_mem q (List.mem_cons_self ..)
      have hq_p := List.mem_filter.mp hq_mem
      have hs_p := List.mem_filter.mp hs_mem
      have hnd' : (q :: s :: tl2).Nodup := hL ▸ hnd
      have hqs : q ≠ s := fun heq => (List.nodup_cons.mp hnd').1 (heq ▸ List.mem_cons_self ..)
      exact ⟨q, s, (List.mem_filter.mp hq_p.1).2, (List.mem_filter.mp hs_p.1).2,
        of_decide_eq_true hq_p.2, of_decide_eq_true hs_p.2, hqs⟩

-- Merging 3-cycles across overlapping sets U1, U2 (|U1| >= 3, |U2| >= 3, p ∈ U1 ∩ U2)!
theorem three_cycles_merge_clean {N : Nat} (G : SlotGroup N) (U₁ U₂ : Fin N → Bool)
    (h1 : HasAll3Cycles G U₁) (h2 : HasAll3Cycles G U₂)
    (hc1 : subCard U₁ ≥ 3) (hc2 : subCard U₂ ≥ 3)
    (p : Fin N) (hp1 : U₁ p = true) (hp2 : U₂ p = true) :
    HasAll3Cycles G (fun x => U₁ x || U₂ x) := by
  obtain ⟨q, s, hq1, hs1, hqp, hsp, hqs⟩ := exists_two_other U₁ hc1 p
  apply three_cycles_from_star G (fun x => U₁ x || U₂ x) p q hqp.symm
  intro y hyU hyp hyq
  by_cases hy1 : U₁ y = true
  · exact h1 p q y hp1 hq1 hy1 hqp.symm hyp.symm hyq.symm
  · have hy2 : U₂ y = true := by simp [hy1] at hyU; exact hyU
    obtain ⟨r₁, r₂, hr1U, hr2U, hr1p, hr2p, hr12⟩ := exists_two_other U₂ hc2 p
    have hex_r : ∃ r : Fin N, U₂ r = true ∧ r ≠ p ∧ r ≠ y := by
      by_cases h1y : r₁ = y
      · exact ⟨r₂, hr2U, hr2p, fun h => hr12 (h1y.trans h.symm)⟩
      · exact ⟨r₁, hr1U, hr1p, h1y⟩
    obtain ⟨r, hr2, hrp, hry⟩ := hex_r
    by_cases hrq : r = q
    · subst hrq; exact h2 p r y hp2 hr2 hy2 hrp.symm hyp.symm hry
    · have hpry : G.mem (threeCycle p r y) = true := h2 p r y hp2 hr2 hy2 hrp.symm hyp.symm hry
      have hpqr : G.mem (threeCycle p q r) = true := by
        by_cases hr1 : U₁ r = true
        · exact h1 p q r hp1 hq1 hr1 hqp.symm hrp.symm (Ne.symm hrq)
        · have hrs : r ≠ s := fun h => hr1 (h ▸ hs1)
          have hys : y ≠ s := fun h => hy1 (h ▸ hs1)
          let g := threeCycle p q s
          have hg : G.mem g = true := h1 p q s hp1 hq1 hs1 hqp.symm hsp.symm hqs
          have hqry : G.mem (threeCycle q r y) = true := by
            have hcg := G.comp_mem hg (G.comp_mem hpry (G.inv_mem hg))
            rw [threeCycle_conj] at hcg
            have hgp : g.toFun p = q := threeCycle_apply_1 hqp.symm hsp.symm hqs
            have hgr : g.toFun r = r := threeCycle_apply_other hrp hrq hrs
            have hgy : g.toFun y = y := threeCycle_apply_other hyp hyq hys
            rw [hgp, hgr, hgy] at hcg; exact hcg
          have hprq_eq : (threeCycle p r y).comp (threeCycle q r y).inv = threeCycle p r q := by
            rw [threeCycle_inv (Ne.symm hrq) hyq.symm hry]
            apply Perm.ext; intro x
            simp only [Perm.comp]
            by_cases c1 : x = p
            · subst x; rw [threeCycle_apply_other hqp.symm hyp.symm hrp.symm, threeCycle_apply_1 hrp.symm hyp.symm hry, threeCycle_apply_1 hrp.symm hqp.symm hrq]
            · by_cases c2 : x = q
              · subst x; rw [threeCycle_apply_1 hyq.symm (Ne.symm hrq) hry.symm, threeCycle_apply_3 hyp.symm hry, threeCycle_apply_3 hqp.symm hrq]
              · by_cases c3 : x = r
                · subst x; rw [threeCycle_apply_3 (Ne.symm hrq) hry.symm, threeCycle_apply_other hqp (Ne.symm hrq) hyq.symm, threeCycle_apply_2 hrp.symm]
                · by_cases c4 : x = y
                  · subst x; rw [threeCycle_apply_2 hyq.symm, threeCycle_apply_2 hrp.symm, threeCycle_apply_other hyp hry.symm hyq]
                  · rw [threeCycle_apply_other c2 c4 c3, threeCycle_apply_other c1 c3 c4, threeCycle_apply_other c1 c3 c2]
          have hprq := G.comp_mem hpry (G.inv_mem hqry)
          rw [hprq_eq] at hprq
          have hpqr' := G.inv_mem hprq
          rw [threeCycle_inv hrp.symm hqp.symm hrq] at hpqr'
          exact hpqr'
      have hprq : G.mem (threeCycle p r q) = true := by
        have hi := G.inv_mem hpqr; rw [threeCycle_inv hqp.symm hrp.symm (Ne.symm hrq)] at hi; exact hi
      let c := threeCycle p r q
      have hcp : c.toFun p = r := threeCycle_apply_1 hrp.symm hqp.symm hrq
      have hcr : c.toFun r = q := threeCycle_apply_2 hrp.symm
      have hcq : c.toFun q = p := threeCycle_apply_3 hqp.symm hrq
      have hcy : c.toFun y = y := threeCycle_apply_other hyp hry.symm hyq
      have hrqy : G.mem (threeCycle r q y) = true := by
        have h := G.comp_mem hprq (G.comp_mem hpry (G.inv_mem hprq))
        rw [threeCycle_conj, hcp, hcr, hcy] at h; exact h
      have hqpy : G.mem (threeCycle q p y) = true := by
        have h := G.comp_mem hprq (G.comp_mem hrqy (G.inv_mem hprq))
        rw [threeCycle_conj, hcr, hcq, hcy] at h; exact h
      have hqyp := G.inv_mem hqpy
      rw [threeCycle_inv hqp hyq.symm hyp.symm] at hqyp
      rw [threeCycle_rot hqp.symm hyp.symm hyq.symm]
      exact hqyp

-- Product of a list of transpositions
def prodSwaps {N : Nat} : List (Fin N × Fin N) → Perm N
  | [] => Perm.id N
  | p :: t => (Perm.swap p.1 p.2).comp (prodSwaps t)

-- Every even-length list of pairwise disjoint pairs in U has its product of swaps in G!
theorem prodSwaps_even_in_G {N : Nat} (G : SlotGroup N) (U : Fin N → Bool) (h3 : HasAll3Cycles G U) :
    ∀ (ps : List (Fin N × Fin N)),
      ps.length % 2 = 0 →
      (∀ p ∈ ps, U p.1 = true ∧ U p.2 = true ∧ p.1 ≠ p.2) →
      (ps.Pairwise fun p q => p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) →
      G.mem (prodSwaps ps) = true := by
  intro ps
  induction hlen : ps.length using Nat.strongRecOn generalizing ps with
  | ind n ih =>
    intro hev hin hdisj
    cases ps with
    | nil => exact G.id_mem
    | cons p1 tl =>
      cases tl with
      | nil => have : [p1].length = 1 := rfl; omega
      | cons p2 rest =>
        simp only [prodSwaps, ← Perm.comp_assoc]
        have hp1 := hin p1 (List.mem_cons_self ..)
        have hp2 := hin p2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hd1 := (List.pairwise_cons.mp hdisj).1 p2 (List.mem_cons_self ..)
        have hpair : G.mem ((Perm.swap p1.1 p1.2).comp (Perm.swap p2.1 p2.2)) = true := by
          rw [doubleSwap_eq_threeCycles hp1.2.2 hd1.1 hd1.2.1 hd1.2.2.1 hd1.2.2.2 hp2.2.2]
          exact G.comp_mem (h3 p1.1 p1.2 p2.1 hp1.1 hp1.2.1 hp2.1 hp1.2.2 hd1.1 hd1.2.2.1)
                           (h3 p1.2 p2.1 p2.2 hp1.2.1 hp2.1 hp2.2.1 hd1.2.2.1 hd1.2.2.2 hp2.2.2)
        have hrest_pw : rest.Pairwise (fun p q => p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) :=
          (List.pairwise_cons.mp (List.pairwise_cons.mp hdisj).2).2
        have hrest_in : ∀ p ∈ rest, U p.1 = true ∧ U p.2 = true ∧ p.1 ≠ p.2 :=
          fun p hp => hin p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
        have hrec := ih rest.length (by have : (p1 :: p2 :: rest).length = rest.length + 2 := rfl; omega) rest rfl
          (by have : (p1 :: p2 :: rest).length = rest.length + 2 := rfl; omega) hrest_in hrest_pw
        exact G.comp_mem hpair hrec

-- ============================================================================
-- Section 8: Block Structure, Even-Width Orbit Axioms & Private Spares (k >= r)
-- ============================================================================

-- Slot indexing: r blocks of size b encoded in Fin (b * r)
def slotIdx (b r : Nat) (i : Fin r) (t : Fin b) : Fin (b * r) :=
  ⟨i.val * b + t.val, by
    have hi : i.val + 1 ≤ r := i.isLt
    have h1 : (i.val + 1) * b ≤ r * b := Nat.mul_le_mul_right b hi
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm r b] at h1
    omega⟩

theorem slotIdx_inj {b r : Nat} {i₁ i₂ : Fin r} {t₁ t₂ : Fin b}
    (h : slotIdx b r i₁ t₁ = slotIdx b r i₂ t₂) : i₁ = i₂ ∧ t₁ = t₂ := by
  have hv := congrArg Fin.val h
  simp only [slotIdx] at hv
  have hb : b > 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) t₁.isLt
  have hq : (b * i₁.val + t₁.val) / b = (b * i₂.val + t₂.val) / b := by
    rw [Nat.mul_comm b i₁.val, Nat.mul_comm b i₂.val]; exact congrArg (· / b) hv
  have hr : (b * i₁.val + t₁.val) % b = (b * i₂.val + t₂.val) % b := by
    rw [Nat.mul_comm b i₁.val, Nat.mul_comm b i₂.val]; exact congrArg (· % b) hv
  rw [Nat.mul_add_div hb, Nat.mul_add_div hb, Nat.div_eq_of_lt t₁.isLt, Nat.div_eq_of_lt t₂.isLt] at hq
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt t₁.isLt, Nat.mod_eq_of_lt t₂.isLt] at hr
  exact ⟨Fin.ext (by omega), Fin.ext hr⟩

def slotBlock {b r : Nat} (_hb : b ≥ 1) (s : Fin (b * r)) : Fin r :=
  ⟨s.val / b, Nat.div_lt_of_lt_mul s.isLt⟩

def slotOff {b r : Nat} (hb : b ≥ 1) (s : Fin (b * r)) : Fin b :=
  ⟨s.val % b, Nat.mod_lt s.val hb⟩

theorem slotIdx_block_off {b r : Nat} (hb : b ≥ 1) (s : Fin (b * r)) :
    slotIdx b r (slotBlock hb s) (slotOff hb s) = s := by
  apply Fin.ext
  simp only [slotIdx, slotBlock, slotOff]
  have h := Nat.div_add_mod s.val b
  rw [Nat.mul_comm] at h; exact h

theorem slotBlock_slotIdx {b r : Nat} (hb : b ≥ 1) (i : Fin r) (t : Fin b) :
    slotBlock hb (slotIdx b r i t) = i := by
  have h := slotIdx_inj (slotIdx_block_off hb (slotIdx b r i t))
  exact h.1

theorem slotOff_slotIdx {b r : Nat} (hb : b ≥ 1) (i : Fin r) (t : Fin b) :
    slotOff hb (slotIdx b r i t) = t := by
  have h := slotIdx_inj (slotIdx_block_off hb (slotIdx b r i t))
  exact h.2

-- Left action of position permutation g ∈ Perm m on Inj n m
def leftCompPerm {n m : Nat} (g : Perm m) (f : Inj n m) : Inj n m where
  toFun s := g.toFun (f.toFun s)
  injective _ _ h := f.injective _ _ (g.inj h)

theorem leftCompPerm_comp {n m : Nat} (g₁ g₂ : Perm m) (f : Inj n m) :
    leftCompPerm (g₁.comp g₂) f = leftCompPerm g₁ (leftCompPerm g₂ f) := Inj.ext fun _ => rfl

theorem leftCompPerm_id {n m : Nat} (f : Inj n m) : leftCompPerm (Perm.id m) f = f := Inj.ext fun _ => rfl

theorem leftCompPerm_compPerm {n m : Nat} (g : Perm m) (f : Inj n m) (σ : Perm n) :
    (leftCompPerm g f).compPerm σ = leftCompPerm g (f.compPerm σ) := Inj.ext fun _ => rfl

-- Whole-block exchange permutation on slots Fin (b * r)
def blockSwap {b r : Nat} (hb : b ≥ 1) (i₁ i₂ : Fin r) : Perm (b * r) where
  toFun s :=
    let i := slotBlock hb s
    let t := slotOff hb s
    if i = i₁ then slotIdx b r i₂ t else if i = i₂ then slotIdx b r i₁ t else s
  invFun s :=
    let i := slotBlock hb s
    let t := slotOff hb s
    if i = i₁ then slotIdx b r i₂ t else if i = i₂ then slotIdx b r i₁ t else s
  left_inv s := by
    by_cases h1 : slotBlock hb s = i₁
    · simp only [h1, ↓reduceIte, slotBlock_slotIdx, slotOff_slotIdx]
      by_cases h12 : i₂ = i₁
      · simp only [h12, ↓reduceIte]; rw [← h1]; exact slotIdx_block_off hb s
      · simp only [h12, ↓reduceIte]; rw [← h1]; exact slotIdx_block_off hb s
    · by_cases h2 : slotBlock hb s = i₂
      · simp only [h1, ↓reduceIte]
        simp only [h2, ↓reduceIte, slotBlock_slotIdx, slotOff_slotIdx]
        rw [← h2]; exact slotIdx_block_off hb s
      · simp [h1, h2]
  right_inv s := by
    by_cases h1 : slotBlock hb s = i₁
    · simp only [h1, ↓reduceIte, slotBlock_slotIdx, slotOff_slotIdx]
      by_cases h12 : i₂ = i₁
      · simp only [h12, ↓reduceIte]; rw [← h1]; exact slotIdx_block_off hb s
      · simp only [h12, ↓reduceIte]; rw [← h1]; exact slotIdx_block_off hb s
    · by_cases h2 : slotBlock hb s = i₂
      · simp only [h1, ↓reduceIte]
        simp only [h2, ↓reduceIte, slotBlock_slotIdx, slotOff_slotIdx]
        rw [← h2]; exact slotIdx_block_off hb s
      · simp [h1, h2]

-- Permuting whole blocks by a permutation π : Perm r
def blockPerm {b r : Nat} (hb : b ≥ 1) (π : Perm r) : Perm (b * r) where
  toFun s := slotIdx b r (π.toFun (slotBlock hb s)) (slotOff hb s)
  invFun s := slotIdx b r (π.invFun (slotBlock hb s)) (slotOff hb s)
  left_inv s := by simp [slotBlock_slotIdx, slotOff_slotIdx, π.left_inv, slotIdx_block_off]
  right_inv s := by simp [slotBlock_slotIdx, slotOff_slotIdx, π.right_inv, slotIdx_block_off]

-- Axioms of Blocks.md §3 for alternating blocks of size b (r blocks, k spares) with transitive positive G-orbit!
structure EvenBlockOrbit {R : Type} [LinOrdCommRing R] {b r k : Nat} (hb : b ≥ 1)
    (F : Inj (b * r) (b * r + k) → R) (G : SlotGroup (b * r + k)) : Prop where
  erasure : ErasureZero F
  intSwap_neg : ∀ (i : Fin r) (t₁ t₂ : Fin b) (f : Inj (b * r) (b * r + k)), t₁ ≠ t₂ →
    F (f.compPerm (Perm.swap (slotIdx b r i t₁) (slotIdx b r i t₂))) = rneg (F f)
  blkSwap_neg : ∀ (i₁ i₂ : Fin r) (f : Inj (b * r) (b * r + k)), i₁ ≠ i₂ →
    F (f.compPerm (blockSwap hb i₁ i₂)) = rneg (F f)
  G_preserves : ∀ g, G.mem g = true → ∀ f, F (leftCompPerm g f) = F f
  pos_transitive : ∀ f₁ f₂, rlt rzero (F f₁) → rlt rzero (F f₂) →
    ∃ g, G.mem g = true ∧ leftCompPerm g f₁ = f₂

-- Helper: any even-length product of internal swaps preserves F!
def flipMaskPerm {b r : Nat} (hb : b ≥ 1) (t₀ t₁ : Fin b) (mask : Fin r → Bool) : Perm (b * r) where
  toFun s :=
    let i := slotBlock hb s
    let t := slotOff hb s
    if mask i then
      if t = t₀ then slotIdx b r i t₁ else if t = t₁ then slotIdx b r i t₀ else s
    else s
  invFun s :=
    let i := slotBlock hb s
    let t := slotOff hb s
    if mask i then
      if t = t₀ then slotIdx b r i t₁ else if t = t₁ then slotIdx b r i t₀ else s
    else s
  left_inv s := by
    by_cases hm : mask (slotBlock hb s) = true
    · simp only [hm, ↓reduceIte]
      by_cases h0 : slotOff hb s = t₀
      · simp only [h0, ↓reduceIte, slotBlock_slotIdx, slotOff_slotIdx, hm]
        by_cases h10 : t₁ = t₀
        · simp only [h10, ↓reduceIte]; rw [← h0]; exact slotIdx_block_off hb s
        · simp only [h10, ↓reduceIte]; rw [← h0]; exact slotIdx_block_off hb s
      · by_cases h1 : slotOff hb s = t₁
        · simp only [h0, ↓reduceIte]
          simp only [h1, ↓reduceIte, slotBlock_slotIdx, slotOff_slotIdx, hm]
          rw [← h1]; exact slotIdx_block_off hb s
        · simp [hm, h0, h1]
    · simp [hm]
  right_inv s := by
    by_cases hm : mask (slotBlock hb s) = true
    · simp only [hm, ↓reduceIte]
      by_cases h0 : slotOff hb s = t₀
      · simp only [h0, ↓reduceIte, slotBlock_slotIdx, slotOff_slotIdx, hm]
        by_cases h10 : t₁ = t₀
        · simp only [h10, ↓reduceIte]; rw [← h0]; exact slotIdx_block_off hb s
        · simp only [h10, ↓reduceIte]; rw [← h0]; exact slotIdx_block_off hb s
      · by_cases h1 : slotOff hb s = t₁
        · simp only [h0, ↓reduceIte]
          simp only [h1, ↓reduceIte, slotBlock_slotIdx, slotOff_slotIdx, hm]
          rw [← h1]; exact slotIdx_block_off hb s
        · simp [hm, h0, h1]
    · simp [hm]

theorem flipMaskPerm_comp {b r : Nat} (hb : b ≥ 1) (t₀ t₁ : Fin b) (m₁ m₂ : Fin r → Bool) :
    (flipMaskPerm hb t₀ t₁ m₁).comp (flipMaskPerm hb t₀ t₁ m₂) =
    flipMaskPerm hb t₀ t₁ (bxorVec m₁ m₂) := by
  apply Perm.ext; intro s
  let j := slotBlock hb s
  let o := slotOff hb s
  have hs : s = slotIdx b r j o := (slotIdx_block_off hb s).symm
  rw [hs]
  simp only [Perm.comp, flipMaskPerm, bxorVec, slotBlock_slotIdx, slotOff_slotIdx]
  cases h1 : m₁ j <;> cases h2 : m₂ j
  · simp [slotBlock_slotIdx, h1]
  · simp only [Bool.false_xor, ↓reduceIte]
    by_cases ht0 : o = t₀
    · simp [ht0, slotBlock_slotIdx, h1]
    · by_cases ht1 : o = t₁
      · simp only [ht0, ↓reduceIte]
        simp [ht1, slotBlock_slotIdx, h1]
      · simp [ht0, ht1, slotBlock_slotIdx, h1]
  · simp [slotBlock_slotIdx, slotOff_slotIdx, h1]
  · simp only [Bool.xor_self, ↓reduceIte]
    by_cases ht0 : o = t₀
    · simp only [ht0, ↓reduceIte, slotBlock_slotIdx, slotOff_slotIdx, h1]
      by_cases h10 : t₁ = t₀
      · simp [h10]
      · simp [h10]
    · by_cases ht1 : o = t₁
      · simp only [ht0, ↓reduceIte]
        simp [ht1, slotBlock_slotIdx, slotOff_slotIdx, h1]
      · simp [ht0, ht1, slotBlock_slotIdx, slotOff_slotIdx, h1]

theorem flipMaskPerm_preserves_F {R : Type} [LinOrdCommRing R] {b r k : Nat} (hb : b ≥ 1)
    {F : Inj (b * r) (b * r + k) → R} {G : SlotGroup (b * r + k)}
    (hOrb : EvenBlockOrbit hb F G) {t₀ t₁ : Fin b} (ht : t₀ ≠ t₁)
    (mask : Fin r → Bool) (f : Inj (b * r) (b * r + k)) :
    F (f.compPerm (flipMaskPerm hb t₀ t₁ mask)) =
    if evenParity mask then F f else rneg (F f) := by
  -- Induction on subCard mask (number of true entries in mask)!
  induction hc : ((allFin r).filter mask).length using Nat.strongRecOn generalizing mask f with
  | ind m ih =>
    cases hfil : (allFin r).filter mask with
    | nil =>
      have hzm : mask = zeroVec r := funext fun i => by
        cases hmi : mask i
        · rfl
        · exfalso
          have hmem : i ∈ (allFin r).filter mask := List.mem_filter.mpr ⟨mem_allFin i, hmi⟩
          rw [hfil] at hmem; cases hmem
      have hid : flipMaskPerm hb t₀ t₁ mask = Perm.id (b * r) := by
        apply Perm.ext; intro s; simp [flipMaskPerm, hzm, zeroVec, Perm.id]
      rw [hid, Inj.compPerm_id]
      simp [evenParity, hfil]
    | cons i0 tl =>
      have hi0 : mask i0 = true := (List.mem_filter.mp (hfil ▸ List.mem_cons_self ..)).2
      let mask' : Fin r → Bool := fun i => if i = i0 then false else mask i
      have hcomp : flipMaskPerm hb t₀ t₁ mask =
          (flipMaskPerm hb t₀ t₁ mask').comp (Perm.swap (slotIdx b r i0 t₀) (slotIdx b r i0 t₁)) := by
        apply Perm.ext; intro s
        simp only [Perm.comp, flipMaskPerm, Perm.swap, mask']
        by_cases hbi : slotBlock hb s = i0
        · by_cases ht0 : slotOff hb s = t₀
          · have hs : s = slotIdx b r i0 t₀ := by rw [← hbi, ← ht0, slotIdx_block_off]
            subst hs; simp [slotBlock_slotIdx, slotOff_slotIdx, hi0]
          · by_cases ht1 : slotOff hb s = t₁
            · have hs : s = slotIdx b r i0 t₁ := by rw [← hbi, ← ht1, slotIdx_block_off]
              subst hs
              have hne : slotIdx b r i0 t₁ ≠ slotIdx b r i0 t₀ := fun h => ht (slotIdx_inj h).2.symm
              simp [slotBlock_slotIdx, slotOff_slotIdx, hi0, hne, ht.symm]
            · have hne0 : s ≠ slotIdx b r i0 t₀ := fun h => ht0 (by rw [h, slotOff_slotIdx])
              have hne1 : s ≠ slotIdx b r i0 t₁ := fun h => ht1 (by rw [h, slotOff_slotIdx])
              simp [hbi, hi0, ht0, ht1, hne0, hne1]
        · have hne0 : s ≠ slotIdx b r i0 t₀ := fun h => hbi (by rw [h, slotBlock_slotIdx])
          have hne1 : s ≠ slotIdx b r i0 t₁ := fun h => hbi (by rw [h, slotBlock_slotIdx])
          simp [hbi, hne0, hne1]
      have hlen' : ((allFin r).filter mask').length + 1 = ((allFin r).filter mask).length := by
        obtain ⟨pre, post, hsp⟩ := List.append_of_mem (mem_allFin i0)
        have hnd := allFin_nodup r; rw [hsp] at hnd
        have h1 := List.nodup_append.mp hnd; have h2 := List.nodup_cons.mp h1.2.1
        have hp : pre.filter mask' = pre.filter mask := List.filter_congr fun x hx => by
          have hne : x ≠ i0 := fun h => h1.2.2 i0 (h ▸ hx) i0 (List.mem_cons_self ..) rfl
          simp [mask', hne]
        have hq : post.filter mask' = post.filter mask := List.filter_congr fun x hx => by
          have hne : x ≠ i0 := fun h => h2.1 (h ▸ hx)
          simp [mask', hne]
        rw [hsp, List.filter_append, List.filter_append, List.filter_cons, List.filter_cons, hp, hq]
        simp [mask', hi0]; omega
      rw [hcomp, ← Inj.compPerm_assoc]
      have hstep := hOrb.intSwap_neg i0 t₀ t₁ (f.compPerm (flipMaskPerm hb t₀ t₁ mask')) ht
      rw [hstep, ih ((allFin r).filter mask').length (by omega) mask' f rfl]
      simp only [evenParity, beq_iff_eq]
      by_cases hp : ((allFin r).filter mask).length % 2 = 0
      · have hp' : ((allFin r).filter mask').length % 2 ≠ 0 := by omega
        simp [hp, hp', rneg_neg]
      · have hp' : ((allFin r).filter mask').length % 2 = 0 := by omega
        simp [hp, hp']

-- Block 3-cycle preserves F (product of two block swaps!)
theorem blockThreeCycle_preserves_F {R : Type} [LinOrdCommRing R] {b r k : Nat} (hb : b ≥ 1)
    {F : Inj (b * r) (b * r + k) → R} {G : SlotGroup (b * r + k)}
    (hOrb : EvenBlockOrbit hb F G) {i₁ i₂ i₃ : Fin r}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (f : Inj (b * r) (b * r + k)) :
    F (f.compPerm (blockPerm hb (threeCycle i₁ i₂ i₃))) = F f := by
  have hcomp : blockPerm hb (threeCycle i₁ i₂ i₃) = (blockSwap hb i₁ i₃).comp (blockSwap hb i₁ i₂) := by
    apply Perm.ext; intro s
    simp only [blockPerm, blockSwap, Perm.comp]
    by_cases h1 : slotBlock hb s = i₁
    · simp only [h1, ↓reduceIte, slotBlock_slotIdx, slotOff_slotIdx, h12.symm]
      by_cases h23 : i₂ = i₃
      · subst h23; simp [threeCycle, Perm.comp, Perm.swap, h12, h12.symm]
      · simp [threeCycle_apply_1 h12 h13 h23, h23]
    · by_cases h2 : slotBlock hb s = i₂
      · simp only [h1, ↓reduceIte]
        simp only [h2, ↓reduceIte, slotBlock_slotIdx, slotOff_slotIdx, threeCycle_apply_2 h12]
      · by_cases h3 : slotBlock hb s = i₃
        · simp only [h1, h2, ↓reduceIte]
          simp only [h3, ↓reduceIte]
          by_cases h23 : i₂ = i₃
          · exact False.elim (h2 (h3.trans h23.symm))
          · rw [threeCycle_apply_3 h13 h23]
        · simp only [h1, h2, h3, ↓reduceIte]
          rw [threeCycle_apply_other h1 h2 h3, slotIdx_block_off]
  rw [hcomp, ← Inj.compPerm_assoc, hOrb.blkSwap_neg i₁ i₂ _ h12, hOrb.blkSwap_neg i₁ i₃ _ h13, rneg_neg]

-- STEP 1 OF BLOCKS.MD §3:
-- For b >= 2, r >= 3, k <= r, and F f0 > 0, there exists a pure-flip lift t ∈ G
-- fixing ALL spares pointwise, acting as swap (t1, t2) on block i, and acting as swap or id on every other block
-- (with at least one other block j0 ≠ i also moved by a single transposition)!
theorem exists_pure_flip_lift {R : Type} [LinOrdCommRing R] {b r k : Nat}
    (hb : b ≥ 2) (hr : r ≥ 3) (hkr : k ≤ r)
    {F : Inj (b * r) (b * r + k) → R} {G : SlotGroup (b * r + k)}
    (hOrb : EvenBlockOrbit (by omega : b ≥ 1) F G)
    (f0 : Inj (b * r) (b * r + k)) (hf0 : rlt rzero (F f0))
    (iTarget : Fin r) (t1 t2 : Fin b) (ht12 : t1 ≠ t2) :
    ∃ (t : Perm (b * r + k)) (act : Fin r → Bool) (u v : Fin r → Fin b) (jOther : Fin r),
      G.mem t = true ∧
      act iTarget = true ∧ u iTarget = t1 ∧ v iTarget = t2 ∧
      jOther ≠ iTarget ∧ act jOther = true ∧
      (∀ j, act j = true → u j ≠ v j) ∧
      (∀ p : Fin (b * r + k), (∀ s : Fin (b * r), f0.toFun s ≠ p) → t.toFun p = p) ∧
      (∀ (j : Fin r) (s : Fin b),
        t.toFun (f0.toFun (slotIdx b r j s)) =
          if act j then
            if s = u j then f0.toFun (slotIdx b r j (v j))
            else if s = v j then f0.toFun (slotIdx b r j (u j))
            else f0.toFun (slotIdx b r j s)
          else f0.toFun (slotIdx b r j s)) := by
  have hb1 : b ≥ 1 := by omega
  have hbr_pos : b * r ≥ 1 := Nat.mul_pos hb1 (by omega)
  -- First rule out k = 0 using erasure_zero_of_k_zero!
  have hk1 : k ≥ 1 := by
    by_contra hk0
    have hkeq : k = 0 := by omega
    subst hkeq
    have hz := erasure_zero_of_k_zero hbr_pos F hOrb.erasure f0
    rw [hz] at hf0
    exact rlt_irrefl rzero hf0
  -- Choose canonical offsets o0 = 0, o1 = 1 in Fin b
  let o0 : Fin b := ⟨0, by omega⟩
  let o1 : Fin b := ⟨1, by omega⟩
  have ho01 : o0 ≠ o1 := fun h => by have := congrArg Fin.val h; simp [o0, o1] at this
  -- Predicate: does g ∈ G induce flipMaskPerm o0 o1 m on f0 for some mask m?
  let inducesMask (g : Perm (b * r + k)) (m : Fin r → Bool) : Prop :=
    leftCompPerm g f0 = f0.compPerm (flipMaskPerm hb1 o0 o1 m)
  -- Unique mask extraction (since f0 is injective and o0 ≠ o1!):
  have hmask_uniq : ∀ g m₁ m₂, inducesMask g m₁ → inducesMask g m₂ → m₁ = m₂ := by
    intro g m₁ m₂ h1 h2
    have heq := h1.symm.trans h2
    funext j
    have hs := congrArg (fun p => p.toFun (slotIdx b r j o0)) heq
    have hs' := f0.injective _ _ hs
    simp only [flipMaskPerm, slotBlock_slotIdx, slotOff_slotIdx, ↓reduceIte] at hs'
    cases hm1 : m₁ j <;> cases hm2 : m₂ j
    · rfl
    · simp [hm1, hm2] at hs'; exact False.elim (ho01 (slotIdx_inj hs').2)
    · simp [hm1, hm2] at hs'; exact False.elim (ho01 (slotIdx_inj hs').2.symm)
    · rfl
  -- Exact spare positions list (size k)
  let isOcc (p : Fin (b * r + k)) : Bool := (allFin (b * r)).any fun s => decide (f0.toFun s = p)
  have hisOcc_iff : ∀ p, isOcc p = true ↔ ∃ s, f0.toFun s = p := by intro p; simp [isOcc, mem_allFin]
  let spares := (allFin (b * r + k)).filter fun p => !isOcc p
  have hspares_len : spares.length = k := by
    have h1 := length_filter_add_not isOcc (allFin (b * r + k))
    have hocc_len : ((allFin (b * r + k)).filter isOcc).length = b * r := by
      let L1 := (allFin (b * r)).map f0.toFun
      let L2 := (allFin (b * r + k)).filter isOcc
      have hnd1 := nodup_map_on (allFin_nodup (b * r)) (fun _ _ _ _ hab => f0.injective _ _ hab)
      have hsame : ∀ p, p ∈ L1 ↔ p ∈ L2 := by intro p; simp [L1, L2, hisOcc_iff, mem_allFin]
      have ha := nodup_length_le_of_subset hnd1 (fun p hp => (hsame p).mp hp)
      have hb' := nodup_length_le_of_subset ((allFin_nodup _).filter _) (fun p hp => (hsame p).mpr hp)
      simp only [L1, L2, List.length_map, allFin, List.length_finRange] at ha hb' ⊢; omega
    simp only [spares, allFin, List.length_finRange] at h1 ⊢
    simp only [allFin] at hocc_len; omega
  -- Bijection Fin k <-> spares via spares.get
  let spAt (idx : Fin k) : Fin (b * r + k) := spares.get ⟨idx.val, by rw [hspares_len]; exact idx.isLt⟩
  have hspAt_mem : ∀ idx, spAt idx ∈ spares := fun idx => List.get_mem _ _
  have hspAt_inj : ∀ a b : Fin k, spAt a = spAt b → a = b := by
    intro a b hab
    have hnd_sp : spares.Nodup := (allFin_nodup _).filter _
    -- Prove nodup_get_inj inline via List.nodup
    have hget : ∀ {α : Type} {l : List α} (hnd : l.Nodup) {i j : Fin l.length}, l.get i = l.get j → i = j := by
      intro α l
      induction l with
      | nil => intro _ i; exact Fin.elim0 i
      | cons x t ih =>
        intro hnd i j heq
        have ⟨hx, ht⟩ := List.nodup_cons.mp hnd
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => rfl
          | succ j' => change x = t.get j' at heq; exact False.elim (hx (heq ▸ List.get_mem t j'))
        | succ i' =>
          cases j using Fin.cases with
          | zero => change t.get i' = x at heq; exact False.elim (hx (heq.symm ▸ List.get_mem t i'))
          | succ j' => exact congrArg Fin.succ (ih ht heq)
    exact Fin.ext (congrArg (Fin.val (n := spares.length)) (hget hnd_sp hab))
  have hspAt_surj : ∀ p, isOcc p = false → ∃ idx : Fin k, spAt idx = p := by
    intro p hp
    have hmem : p ∈ spares := List.mem_filter.mpr ⟨mem_allFin p, by simp [hp]⟩
    -- Find index of p in spares
    have hfind : ∀ {α : Type} (l : List α) (x : α), x ∈ l → ∃ i : Fin l.length, l.get i = x := by
      intro α l x hx
      induction l with
      | nil => cases hx
      | cons a t ih =>
        rcases List.mem_cons.mp hx with rfl | ht
        · exact ⟨⟨0, Nat.succ_pos _⟩, rfl⟩
        · obtain ⟨i, hi⟩ := ih ht
          exact ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, hi⟩
    obtain ⟨i, hi⟩ := hfind spares p hmem
    exact ⟨⟨i.val, by have := i.isLt; omega⟩, hi⟩
  -- For any g preserving occupied set (in particular inducing a mask), g restricts to a Perm k on spares!
  have hg_pres_spares : ∀ g m, inducesMask g m → ∀ idx : Fin k, isOcc (g.toFun (spAt idx)) = false := by
    intro g m hgm idx
    cases h : isOcc (g.toFun (spAt idx))
    · rfl
    · exfalso
      obtain ⟨s, hs⟩ := (hisOcc_iff _).mp h
      have hinv := congrArg (fun p => p.toFun ((flipMaskPerm hb1 o0 o1 m).invFun s)) hgm
      simp only [leftCompPerm, Inj.compPerm, (flipMaskPerm hb1 o0 o1 m).right_inv] at hinv
      have hsp_eq := g.inj (hs.symm.trans hinv.symm)
      have hocc_sp : isOcc (spAt idx) = true := (hisOcc_iff _).mpr ⟨_, hsp_eq.symm⟩
      have hnot_sp := (List.mem_filter.mp (hspAt_mem idx)).2
      simp [hocc_sp] at hnot_sp
  -- Claim: There exists a nontrivial pure-flip lift t0 ∈ G with mask m0 ≠ zeroVec fixing ALL spares!
  have hex_t0 : ∃ (t0 : Perm (b * r + k)) (m0 : Fin r → Bool),
      G.mem t0 = true ∧ inducesMask t0 m0 ∧ m0 ≠ zeroVec r ∧
      (∀ p, (∀ s, f0.toFun s ≠ p) → t0.toFun p = p) := by
    by_contra hno
    -- If NO nontrivial pure-flip lift fixes all spares, then the spare restriction gives a subgroup H0 <= S_k
    -- with a surjective homomorphism ψ : H0 -> EvenVec r (contradicting no_C2_quotient_of_Sk!!)!
    let liftsMask (σ : Perm k) (m : Fin r → Bool) : Prop :=
      ∃ g : Perm (b * r + k), G.mem g = true ∧ inducesMask g m ∧
        ∀ idx : Fin k, g.toFun (spAt idx) = spAt (σ.toFun idx)
    -- By hno, σ UNIQUELY determines m (if g1, g2 have same spare action σ, then g1⁻¹ g2 fixes all spares -> same mask!)
    have hσ_uniq_m : ∀ σ m₁ m₂, liftsMask σ m₁ → liftsMask σ m₂ → m₁ = m₂ := by
      rintro σ m₁ m₂ ⟨g₁, hg₁, hm₁, hs₁⟩ ⟨g₂, hg₂, hm₂, hs₂⟩
      let g := g₁.inv.comp g₂
      have hg : G.mem g = true := G.comp_mem (G.inv_mem hg₁) hg₂
      have hgm : inducesMask g (bxorVec m₁ m₂) := by
        unfold inducesMask
        apply Inj.ext; intro s
        have h2 := congrArg (fun p => p.toFun s) hm₂
        simp only [leftCompPerm, Inj.compPerm] at h2 ⊢
        simp only [g, Perm.comp, Perm.inv, h2]
        -- Note flipMaskPerm is its own inverse: (flipMaskPerm m1)⁻¹ = flipMaskPerm m1
        have hlinv : ∀ (m : Fin r → Bool) (x : Fin (b * r)),
            (flipMaskPerm hb1 o0 o1 m).toFun ((flipMaskPerm hb1 o0 o1 m).toFun x) = x :=
          fun m x => (flipMaskPerm hb1 o0 o1 m).left_inv x
        have heq1 := congrArg (fun p => p.toFun ((flipMaskPerm hb1 o0 o1 (bxorVec m₁ m₂)).toFun s)) hm₁
        simp only [leftCompPerm, Inj.compPerm] at heq1
        rw [← flipMaskPerm_comp, Perm.comp] at heq1
        have hcancel : (flipMaskPerm hb1 o0 o1 m₁).toFun ((flipMaskPerm hb1 o0 o1 m₁).toFun ((flipMaskPerm hb1 o0 o1 m₂).toFun s)) =
                       (flipMaskPerm hb1 o0 o1 m₂).toFun s := hlinv m₁ _
        rw [hcancel] at heq1
        have heq2 := congrArg g₁.invFun heq1
        rw [g₁.left_inv] at heq2
        rw [← flipMaskPerm_comp]
        exact heq2.symm
      have hg_fix_sp : ∀ p, (∀ s, f0.toFun s ≠ p) → g.toFun p = p := by
        intro p hp
        have hno_occ : isOcc p = false := by
          cases h : isOcc p
          · rfl
          · obtain ⟨s, hs⟩ := (hisOcc_iff p).mp h; exact False.elim (hp s hs)
        obtain ⟨idx, rfl⟩ := hspAt_surj p hno_occ
        simp only [g, Perm.comp, Perm.inv, hs₂ idx, ← hs₁ idx, g₁.left_inv]
      by_contra hne_m
      have hne_z : bxorVec m₁ m₂ ≠ zeroVec r := fun hz => hne_m (funext fun i => by
        have hi := congrFun hz i; simp only [bxorVec, zeroVec] at hi
        cases c1 : m₁ i <;> cases c2 : m₂ i <;> simp [c1, c2] at hi ⊢)
      exact hno ⟨g, bxorVec m₁ m₂, hg, hgm, hne_z, hg_fix_sp⟩
    -- Build subgroup H0 <= S_k of spare actions that lift some mask
    let inH0 (σ : Perm k) : Prop := ∃ m : Fin r → Bool, liftsMask σ m
    let H0 : SlotGroup k :=
      { mem := fun σ => @decide (inH0 σ) (Classical.propDecidable _)
        id_mem := @decide_eq_true (inH0 (Perm.id k)) (Classical.propDecidable _)
          ⟨zeroVec r, Perm.id (b * r + k), G.id_mem,
            Inj.ext fun s => by simp [leftCompPerm, Inj.compPerm, Perm.id, flipMaskPerm, zeroVec],
            fun _ => rfl⟩
        comp_mem := fun {σ₁ σ₂} h1 h2 => by
          obtain ⟨m₁, g₁, hg₁, hm₁, hs₁⟩ := @of_decide_eq_true (inH0 σ₁) (Classical.propDecidable _) h1
          obtain ⟨m₂, g₂, hg₂, hm₂, hs₂⟩ := @of_decide_eq_true (inH0 σ₂) (Classical.propDecidable _) h2
          exact @decide_eq_true (inH0 (σ₁.comp σ₂)) (Classical.propDecidable _)
            ⟨bxorVec m₁ m₂, g₁.comp g₂, G.comp_mem hg₁ hg₂,
              by unfold inducesMask; rw [leftCompPerm_comp, hm₂, ← leftCompPerm_compPerm, hm₁, Inj.compPerm_assoc, flipMaskPerm_comp],
              fun idx => by simp [Perm.comp, hs₂, hs₁]⟩
        inv_mem := fun {σ} h => by
          obtain ⟨m, g, hg, hm, hs⟩ := @of_decide_eq_true (inH0 σ) (Classical.propDecidable _) h
          exact @decide_eq_true (inH0 σ.inv) (Classical.propDecidable _)
            ⟨m, g.inv, G.inv_mem hg,
              by
                unfold inducesMask
                apply Inj.ext; intro s
                have h1 := congrArg (fun p => p.toFun ((flipMaskPerm hb1 o0 o1 m).toFun s)) hm
                simp only [leftCompPerm, Inj.compPerm] at h1 ⊢
                have hsq : (flipMaskPerm hb1 o0 o1 m).toFun ((flipMaskPerm hb1 o0 o1 m).toFun s) = s :=
                  (flipMaskPerm hb1 o0 o1 m).left_inv s
                rw [hsq] at h1
                have h2 := congrArg g.invFun h1
                rw [g.left_inv] at h2
                exact h2.symm,
              fun idx => by
                have h1 := hs (σ.invFun idx)
                rw [σ.right_inv] at h1
                have h2 := congrArg g.invFun h1
                rw [g.left_inv] at h2
                exact h2.symm⟩ }
    let ψ (σ : Perm k) : Fin r → Bool :=
      @dite _ (inH0 σ) (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => zeroVec r)
    have hψ_spec : ∀ σ, H0.mem σ = true → liftsMask σ (ψ σ) := by
      intro σ hσ
      have hi : inH0 σ := @of_decide_eq_true (inH0 σ) (Classical.propDecidable _) hσ
      dsimp only [ψ]
      split
      · exact Classical.choose_spec _
      · contradiction
    have hψ_hom : ∀ σ₁ σ₂, H0.mem σ₁ = true → H0.mem σ₂ = true → ψ (σ₁.comp σ₂) = bxorVec (ψ σ₁) (ψ σ₂) := by
      intro σ₁ σ₂ h1 h2
      obtain ⟨g₁, hg₁, hm₁, hs₁⟩ := hψ_spec σ₁ h1
      obtain ⟨g₂, hg₂, hm₂, hs₂⟩ := hψ_spec σ₂ h2
      have hcomp_lift : liftsMask (σ₁.comp σ₂) (bxorVec (ψ σ₁) (ψ σ₂)) :=
        ⟨g₁.comp g₂, G.comp_mem hg₁ hg₂,
          by unfold inducesMask; rw [leftCompPerm_comp, hm₂, ← leftCompPerm_compPerm, hm₁, Inj.compPerm_assoc, flipMaskPerm_comp],
          fun idx => by simp [Perm.comp, hs₂, hs₁]⟩
      exact hσ_uniq_m (σ₁.comp σ₂) _ _ (hψ_spec _ (H0.comp_mem h1 h2)) hcomp_lift
    have hψ_surj : ∀ m : Fin r → Bool, evenParity m = true → ∃ σ, H0.mem σ = true ∧ ψ σ = m := by
      intro m hm_ev
      have hf_pos : rlt rzero (F (f0.compPerm (flipMaskPerm hb1 o0 o1 m))) := by
        rw [flipMaskPerm_preserves_F hb1 hOrb ho01 m f0, hm_ev]; exact hf0
      obtain ⟨g, hg, hgm⟩ := hOrb.pos_transitive f0 _ hf0 hf_pos
      -- Restrict g to spares -> σ : Perm k
      let σfun (idx : Fin k) : Fin k := Classical.choose (hspAt_surj _ (hg_pres_spares g m hgm idx))
      have hσ_spec : ∀ idx, spAt (σfun idx) = g.toFun (spAt idx) :=
        fun idx => Classical.choose_spec (hspAt_surj _ (hg_pres_spares g m hgm idx))
      let σ : Perm k := Perm.ofInj σfun fun a b hab => hspAt_inj a b (g.inj (by rw [← hσ_spec a, ← hσ_spec b, hab]))
      have hlift : liftsMask σ m := ⟨g, hg, hgm, fun idx => (hσ_spec idx).symm⟩
      have hσ_H0 : H0.mem σ = true := @decide_eq_true (inH0 σ) (Classical.propDecidable _) ⟨m, hlift⟩
      exact ⟨σ, hσ_H0, hσ_uniq_m σ (ψ σ) m (hψ_spec σ hσ_H0) hlift⟩
    exact no_C2_quotient_of_Sk hr hk1 hkr H0 ψ hψ_hom hψ_surj
  -- Now we have t0 ∈ G with m0 ≠ 0 fixing ALL spares!
  obtain ⟨t0, m0, ht0_G, ht0_m, hm0_ne, ht0_sp⟩ := hex_t0
  -- m0 MUST have even parity (since t0 preserves F(f0) > 0!) and ≥ 2 active blocks!
  have hm0_ev : evenParity m0 = true := by
    have h1 := hOrb.G_preserves t0 ht0_G f0
    rw [ht0_m, flipMaskPerm_preserves_F hb1 hOrb ho01 m0 f0] at h1
    cases he : evenParity m0
    · simp only [he] at h1
      have hz := rneg_eq_self_imp_zero h1
      rw [hz] at hf0; exact False.elim (rlt_irrefl rzero hf0)
    · rfl
  have hex_i1 : ∃ i1 : Fin r, m0 i1 = true := by
    by_contra hnone; apply hm0_ne; funext j
    cases hj : m0 j; rfl; exact False.elim (hnone ⟨j, hj⟩)
  obtain ⟨i1, hi1⟩ := hex_i1
  have hex_i2 : ∃ i2 : Fin r, i2 ≠ i1 ∧ m0 i2 = true := by
    by_contra hnone
    -- If only i1 is true in m0, then ((allFin r).filter m0).length = 1, contradicting evenParity m0 = true!
    have hsame : ∀ j, j ∈ (allFin r).filter m0 ↔ j ∈ [i1] := by
      intro j; simp only [List.mem_filter, mem_allFin, true_and, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · intro hj; by_contra hne; exact hnone ⟨j, hne, hj⟩
      · rintro rfl; exact hi1
    have h1 := nodup_length_le_of_subset ((allFin_nodup r).filter _) (fun j hj => (hsame j).mp hj)
    have h2 := nodup_length_le_of_subset (by simp : ([i1] : List (Fin r)).Nodup) (fun j hj => (hsame j).mpr hj)
    simp only [List.length_cons, List.length_nil] at h1 h2
    simp only [evenParity, beq_iff_eq] at hm0_ev; omega
  obtain ⟨i2, hi2_ne, hi2⟩ := hex_i2
  -- Step 1b: Conjugate t0 by an even block permutation π ∈ A_r sending i1 ↦ iTarget!
  have hex_π : ∃ π : Perm r, π.toFun i1 = iTarget ∧
      ∃ hB : Perm (b * r + k), G.mem hB = true ∧ leftCompPerm hB f0 = f0.compPerm (blockPerm hb1 π) := by
    by_cases heq : i1 = iTarget
    · subst heq
      exact ⟨Perm.id r, rfl, Perm.id (b * r + k), G.id_mem,
        Inj.ext fun s => by simp [leftCompPerm, Inj.compPerm, Perm.id, blockPerm, slotIdx_block_off]⟩
    · -- Pick a third block i3 ∉ {i1, iTarget} (exists since r >= 3!)
      obtain ⟨q, s, _, _, hq1, hs1, hqs⟩ := exists_two_other (fun _ : Fin r => true)
        (by
          unfold subCard
          have hfl : ((allFin r).filter fun _ : Fin r => true) = allFin r := by
            induction (allFin r) with
            | nil => rfl
            | cons a t ih => simp [ih]
          rw [hfl]; simp [allFin, List.length_finRange]; omega) i1
      have hex3 : ∃ i3 : Fin r, i3 ≠ i1 ∧ i3 ≠ iTarget := by
        by_cases hqt : q = iTarget
        · exact ⟨s, hs1, fun h => hqs (hqt.trans h.symm)⟩
        · exact ⟨q, hq1, hqt⟩
      obtain ⟨i3, hi3_1, hi3_t⟩ := hex3
      let π := threeCycle i1 iTarget i3
      have hπ_i1 : π.toFun i1 = iTarget := threeCycle_apply_1 heq hi3_1.symm hi3_t.symm
      have hfB_pos : rlt rzero (F (f0.compPerm (blockPerm hb1 π))) := by
        rw [blockThreeCycle_preserves_F hb1 hOrb heq hi3_1.symm f0]; exact hf0
      obtain ⟨hB, hhB_G, hhB_eq⟩ := hOrb.pos_transitive f0 _ hf0 hfB_pos
      exact ⟨π, hπ_i1, hB, hhB_G, hhB_eq⟩
  obtain ⟨π, hπ_i1, hB, hhB_G, hhB_eq⟩ := hex_π
  let t1_perm := hB.comp (t0.comp hB.inv)
  have ht1_G : G.mem t1_perm = true := G.comp_mem hhB_G (G.comp_mem ht0_G (G.inv_mem hhB_G))
  let act : Fin r → Bool := fun j => m0 (π.invFun j)
  have hact_target : act iTarget = true := by simp [act, ← hπ_i1, π.left_inv, hi1]
  let jOther : Fin r := π.toFun i2
  have hjOther_ne : jOther ≠ iTarget := fun h => hi2_ne (π.inj (h.trans hπ_i1.symm))
  have hjOther_act : act jOther = true := by simp [act, jOther, π.left_inv, hi2]
  have ht1_on_f0 : leftCompPerm t1_perm f0 = f0.compPerm (flipMaskPerm hb1 o0 o1 act) := by
    apply Inj.ext; intro s
    have h1 := congrArg (fun p => p.toFun (blockPerm hb1 π.inv |>.toFun s)) hhB_eq
    have h2 := congrArg (fun p => p.toFun ((flipMaskPerm hb1 o0 o1 m0).toFun ((blockPerm hb1 π.inv).toFun s))) hhB_eq
    have h3 := congrArg (fun p => p.toFun ((blockPerm hb1 π.inv).toFun s)) ht0_m
    simp only [leftCompPerm, Inj.compPerm] at h1 h2 h3
    have hbp_inv : (blockPerm hb1 π).toFun ((blockPerm hb1 π.inv).toFun s) = s := by
      simp [blockPerm, Perm.inv, slotBlock_slotIdx, slotOff_slotIdx, π.right_inv, slotIdx_block_off]
    rw [hbp_inv] at h1
    have h1' := congrArg hB.invFun h1
    rw [hB.left_inv] at h1'
    change hB.toFun (t0.toFun (hB.invFun (f0.toFun s))) = f0.toFun ((flipMaskPerm hb1 o0 o1 act).toFun s)
    rw [← h1', h3, h2]
    congr 1
    simp only [blockPerm, Perm.inv, flipMaskPerm, slotBlock_slotIdx, slotOff_slotIdx, act]
    by_cases hm : m0 (π.invFun (slotBlock hb1 s)) = true
    · simp only [hm, ↓reduceIte]
      by_cases c0 : slotOff hb1 s = o0
      · simp [c0, slotBlock_slotIdx, slotOff_slotIdx, π.right_inv]
      · by_cases c1 : slotOff hb1 s = o1
        · simp [c1, ho01.symm, slotBlock_slotIdx, slotOff_slotIdx, π.right_inv]
        · simp [c0, c1, slotBlock_slotIdx, slotOff_slotIdx, π.right_inv, slotIdx_block_off]
    · simp [hm, slotBlock_slotIdx, slotOff_slotIdx, π.right_inv, slotIdx_block_off]
  have ht1_sp : ∀ p, (∀ s, f0.toFun s ≠ p) → t1_perm.toFun p = p := by
    intro p hp
    have hinv_sp : ∀ s, f0.toFun s ≠ hB.invFun p := fun s hs => by
      have h1 := congrArg (fun q => q.toFun s) hhB_eq
      simp only [leftCompPerm, Inj.compPerm] at h1
      have h2 := congrArg hB.toFun hs
      rw [hB.right_inv, h1] at h2
      exact hp _ h2
    simp only [t1_perm, Perm.comp, Perm.inv, ht0_sp _ hinv_sp, hB.right_inv]
  -- Step 1c: Conjugate t1_perm inside block iTarget so {o0, o1} ↦ {t1, t2}!
  -- Build a permutation ρ : Perm b sending o0 ↦ t1 and o1 ↦ t2!
  let ρ1 : Perm b := Perm.swap o0 t1
  let o1' := ρ1.toFun o1
  let ρ2 : Perm b := Perm.swap o1' t2
  let ρ : Perm b := ρ2.comp ρ1
  have hρ_o0 : ρ.toFun o0 = t1 := by
    have h1 : ρ1.toFun o0 = t1 := by simp [ρ1, Perm.swap]
    have hne : t1 ≠ o1' := fun h => ho01 (ρ1.inj (h1.trans h))
    simp [ρ, Perm.comp, h1, ρ2, Perm.swap, hne, ht12]
  have hρ_o1 : ρ.toFun o1 = t2 := by
    simp [ρ, Perm.comp, o1', ρ2, Perm.swap]
  -- Lift ρ on block iTarget (with parity correction on jOther if needed!) to hI ∈ G!
  -- Specifically: ρ is a product of 2 swaps (ρ2 ∘ ρ1), each either id (when endpoints equal) or a swap!
  -- So ρ is a composition of at most 2 swaps; lift each swap paired with swap(o0, o1) on jOther? Even better:
  -- ρ1 = swap o0 t1 and ρ2 = swap o1' t2!
  -- If o0 = t1, ρ1 = id (even); else pair ρ1 on iTarget with swap(o0, o1) on jOther (product of 2 swaps -> preserves F!).
  -- Same for ρ2! So hI is just hI2 ∘ hI1 where each is an internal swap-pair (fixes F(f0) > 0, preserves all blocks)!
  let liftOneSwap (a c : Fin b) : { p : Perm (b * r) × (Fin b → Fin b) //
      (∀ f, F (f.compPerm p.1) = F f) ∧
      (∀ s, p.1.toFun (slotIdx b r iTarget s) = slotIdx b r iTarget ((Perm.swap a c).toFun s)) ∧
      (∀ j s, j ≠ iTarget → j ≠ jOther → p.1.toFun (slotIdx b r j s) = slotIdx b r j s) ∧
      (∀ s, p.1.toFun (slotIdx b r jOther s) = slotIdx b r jOther (p.2 s)) ∧
      (∀ x y, p.2 x = p.2 y → x = y) ∧ (∀ x, p.2 (p.2 x) = x) } :=
    if hac : a = c then
      ⟨(Perm.id (b * r), fun x => x),
        ⟨fun f => by rw [Inj.compPerm_id],
         fun s => by subst c; by_cases h1 : s = a <;> simp [Perm.id, Perm.swap, h1],
         fun _ _ _ _ => rfl, fun _ => rfl, fun _ _ h => h, fun _ => rfl⟩⟩
    else
      ⟨((Perm.swap (slotIdx b r iTarget a) (slotIdx b r iTarget c)).comp
         (Perm.swap (slotIdx b r jOther o0) (slotIdx b r jOther o1)),
        (Perm.swap o0 o1).toFun),
       ⟨fun f => by rw [← Inj.compPerm_assoc, hOrb.intSwap_neg jOther o0 o1 _ ho01,
               hOrb.intSwap_neg iTarget a c _ hac, rneg_neg],
        fun s => by
          have hne0 : slotIdx b r iTarget s ≠ slotIdx b r jOther o0 := fun h => hjOther_ne (slotIdx_inj h).1.symm
          have hne1 : slotIdx b r iTarget s ≠ slotIdx b r jOther o1 := fun h => hjOther_ne (slotIdx_inj h).1.symm
          simp only [Perm.comp, Perm.swap, hne0, hne1, ↓reduceIte]
          by_cases h1 : s = a
          · subst s; simp
          · by_cases h2 : s = c
            · subst s
              have hne : slotIdx b r iTarget c ≠ slotIdx b r iTarget a := fun h => hac (slotIdx_inj h).2.symm
              simp [hne, h1]
            · have hna : slotIdx b r iTarget s ≠ slotIdx b r iTarget a := fun h => h1 (slotIdx_inj h).2
              have hnc : slotIdx b r iTarget s ≠ slotIdx b r iTarget c := fun h => h2 (slotIdx_inj h).2
              simp [hna, hnc, h1, h2],
        fun j s hji hjo => by
          have h1 : slotIdx b r j s ≠ slotIdx b r jOther o0 := fun h => hjo (slotIdx_inj h).1
          have h2 : slotIdx b r j s ≠ slotIdx b r jOther o1 := fun h => hjo (slotIdx_inj h).1
          have h3 : slotIdx b r j s ≠ slotIdx b r iTarget a := fun h => hji (slotIdx_inj h).1
          have h4 : slotIdx b r j s ≠ slotIdx b r iTarget c := fun h => hji (slotIdx_inj h).1
          simp [Perm.comp, Perm.swap, h1, h2, h3, h4],
        fun s => by
          simp only [Perm.comp, Perm.swap]
          by_cases h1 : s = o0
          · subst s
            have ha : slotIdx b r jOther o1 ≠ slotIdx b r iTarget a := fun h => hjOther_ne (slotIdx_inj h).1
            have hc : slotIdx b r jOther o1 ≠ slotIdx b r iTarget c := fun h => hjOther_ne (slotIdx_inj h).1
            simp [ha, hc]
          · by_cases h2 : s = o1
            · subst s
              have hne : slotIdx b r jOther o1 ≠ slotIdx b r jOther o0 := fun h => ho01 (slotIdx_inj h).2.symm
              have ha : slotIdx b r jOther o0 ≠ slotIdx b r iTarget a := fun h => hjOther_ne (slotIdx_inj h).1
              have hc : slotIdx b r jOther o0 ≠ slotIdx b r iTarget c := fun h => hjOther_ne (slotIdx_inj h).1
              simp [hne, h1, ha, hc]
            · have hn0 : slotIdx b r jOther s ≠ slotIdx b r jOther o0 := fun h => h1 (slotIdx_inj h).2
              have hn1 : slotIdx b r jOther s ≠ slotIdx b r jOther o1 := fun h => h2 (slotIdx_inj h).2
              have ha : slotIdx b r jOther s ≠ slotIdx b r iTarget a := fun h => hjOther_ne (slotIdx_inj h).1
              have hc : slotIdx b r jOther s ≠ slotIdx b r iTarget c := fun h => hjOther_ne (slotIdx_inj h).1
              simp [hn0, hn1, h1, h2, ha, hc],
        fun _ _ h => (Perm.swap o0 o1).inj h,
        fun x => (Perm.swap o0 o1).left_inv x⟩⟩
  let L1 := liftOneSwap o0 t1
  let L2 := liftOneSwap o1' t2
  let σSlot : Perm (b * r) := L2.1.1.comp L1.1.1
  have hF_σ : F (f0.compPerm σSlot) = F f0 := by
    rw [← Inj.compPerm_assoc, L1.2.1, L2.2.1]
  obtain ⟨hI, hhI_G, hhI_eq⟩ := hOrb.pos_transitive f0 (f0.compPerm σSlot) hf0 (hF_σ.symm ▸ hf0)
  -- Final pure-flip lift: t = hI ∘ t1_perm ∘ hI⁻¹!
  let tFinal := hI.comp (t1_perm.comp hI.inv)
  have htFinal_G : G.mem tFinal = true := G.comp_mem hhI_G (G.comp_mem ht1_G (G.inv_mem hhI_G))
  -- Note: on block jOther, L2.1.2 ∘ L1.1.2 is either id or swap o0 o1, which ALWAYS maps {o0, o1} to {o0, o1}!
  let u : Fin r → Fin b := fun j => if j = iTarget then t1 else o0
  let v : Fin r → Fin b := fun j => if j = iTarget then t2 else o1
  refine ⟨tFinal, act, u, v, jOther, htFinal_G, hact_target, by simp [u], by simp [v],
    hjOther_ne, hjOther_act, ?_, ?_, ?_⟩
  · intro j _; by_cases hj : j = iTarget <;> simp [u, v, hj, ht12, ho01]
  · intro p hp
    have hinv_sp : ∀ s, f0.toFun s ≠ hI.invFun p := fun s hs => by
      have h1 := congrArg (fun q => q.toFun s) hhI_eq
      simp only [leftCompPerm, Inj.compPerm] at h1
      have h2 := congrArg hI.toFun hs
      rw [hI.right_inv, h1] at h2
      exact hp _ h2
    simp only [tFinal, Perm.comp, Perm.inv, ht1_sp _ hinv_sp, hI.right_inv]
  · intro j s
    -- Compute tFinal (f0 (j, s)) via hhI_eq and ht1_on_f0!
    -- Let s0 := σSlot.invFun (slotIdx b r j s); then hI (f0 s0) = f0 (slotIdx b r j s)!
    have h_conj_slot : ∀ x : Fin (b * r),
        tFinal.toFun (f0.toFun (σSlot.toFun x)) =
        f0.toFun (σSlot.toFun ((flipMaskPerm hb1 o0 o1 act).toFun x)) := by
      intro x
      have h1 := congrArg (fun q => q.toFun x) hhI_eq
      have h2 := congrArg (fun q => q.toFun x) ht1_on_f0
      have h3 := congrArg (fun q => q.toFun ((flipMaskPerm hb1 o0 o1 act).toFun x)) hhI_eq
      simp only [leftCompPerm, Inj.compPerm] at h1 h2 h3
      simp only [tFinal, Perm.comp, Perm.inv, ← h1, hI.left_inv, h2, h3]
    have hσ_target : ∀ x : Fin b, σSlot.toFun (slotIdx b r iTarget x) = slotIdx b r iTarget (ρ.toFun x) := by
      intro x; simp [σSlot, Perm.comp, L1.2.2.1, L2.2.2.1, ρ, ρ1, ρ2]
    have hσ_other : ∀ x : Fin b, σSlot.toFun (slotIdx b r jOther x) = slotIdx b r jOther (L2.1.2 (L1.1.2 x)) := by
      intro x; simp [σSlot, Perm.comp, L1.2.2.2.2.1, L2.2.2.2.2.1]
    have hσ_rest : ∀ j' x, j' ≠ iTarget → j' ≠ jOther → σSlot.toFun (slotIdx b r j' x) = slotIdx b r j' x := by
      intro j' x hji hjo; simp [σSlot, Perm.comp, L1.2.2.2.1 j' x hji hjo, L2.2.2.2.1 j' x hji hjo]
    by_cases hjt : j = iTarget
    · subst j
      have hstep := h_conj_slot (slotIdx b r iTarget (ρ.invFun s))
      rw [hσ_target, ρ.right_inv] at hstep
      rw [hstep]
      simp only [hact_target, ↓reduceIte, u, v, flipMaskPerm, slotBlock_slotIdx, slotOff_slotIdx]
      by_cases hs1 : s = t1
      · subst s
        have hri : ρ.invFun t1 = o0 := by rw [← hρ_o0, ρ.left_inv]
        simp [hri, hσ_target, hρ_o1]
      · by_cases hs2 : s = t2
        · subst s
          have hri : ρ.invFun t2 = o1 := by rw [← hρ_o1, ρ.left_inv]
          simp [hri, ho01.symm, hσ_target, hρ_o0, hs1]
        · have hn0 : ρ.invFun s ≠ o0 := fun h => hs1 (by rw [← hρ_o0, ← h, ρ.right_inv])
          have hn1 : ρ.invFun s ≠ o1 := fun h => hs2 (by rw [← hρ_o1, ← h, ρ.right_inv])
          simp [hn0, hn1, hs1, hs2, hσ_target, ρ.right_inv]
    · by_cases hjo : j = jOther
      · subst j
        -- On jOther, ψ := L2.1.2 ∘ L1.1.2 is an involution that is either id or swap o0 o1,
        -- so ψ ALWAYS commutes with swap o0 o1!!
        have h_sw_case : ∀ a c, (liftOneSwap a c).1.2 = (fun z => z) ∨ (liftOneSwap a c).1.2 = (Perm.swap o0 o1).toFun := by
          intro a c; dsimp only [liftOneSwap]; split
          · exact Or.inl rfl
          · exact Or.inr rfl
        have h1_c : L1.1.2 = (fun z => z) ∨ L1.1.2 = (Perm.swap o0 o1).toFun := h_sw_case o0 t1
        have h2_c : L2.1.2 = (fun z => z) ∨ L2.1.2 = (Perm.swap o0 o1).toFun := h_sw_case o1' t2
        have hsw2 : ∀ z : Fin b, (Perm.swap o0 o1).toFun ((Perm.swap o0 o1).toFun z) = z :=
          fun z => (Perm.swap o0 o1).left_inv z
        let ψj : Fin b → Fin b := fun x => L2.1.2 (L1.1.2 x)
        have hψ_inv : ∀ x, ψj (ψj x) = x := by
          intro x
          rcases h1_c with h1 | h1 <;> rcases h2_c with h2 | h2
          · simp [ψj, h1, h2]
          · simp [ψj, h1, h2, hsw2]
          · simp [ψj, h1, h2, hsw2]
          · simp [ψj, h1, h2, hsw2]
        have hψ_comm : ∀ x, ψj ((Perm.swap o0 o1).toFun (ψj x)) = (Perm.swap o0 o1).toFun x := by
          intro x
          rcases h1_c with h1 | h1 <;> rcases h2_c with h2 | h2
          · simp [ψj, h1, h2]
          · simp [ψj, h1, h2, hsw2]
          · simp [ψj, h1, h2, hsw2]
          · simp [ψj, h1, h2, hsw2]
        have hstep := h_conj_slot (slotIdx b r jOther (ψj s))
        rw [hσ_other] at hstep
        change tFinal.toFun (f0.toFun (slotIdx b r jOther (ψj (ψj s)))) = _ at hstep
        rw [hψ_inv s] at hstep
        rw [hstep]
        simp only [hjOther_act, ↓reduceIte, u, v, hjt, flipMaskPerm, slotBlock_slotIdx, slotOff_slotIdx]
        have hfl_eq : (if ψj s = o0 then slotIdx b r jOther o1 else if ψj s = o1 then slotIdx b r jOther o0 else slotIdx b r jOther (ψj s)) =
                      slotIdx b r jOther ((Perm.swap o0 o1).toFun (ψj s)) := by
          simp only [Perm.swap]
          by_cases h1 : ψj s = o0
          · simp [h1]
          · simp only [h1, ↓reduceIte]; by_cases h2 : ψj s = o1 <;> simp [h2]
        rw [hfl_eq, hσ_other]
        change f0.toFun (slotIdx b r jOther (ψj ((Perm.swap o0 o1).toFun (ψj s)))) = _
        rw [hψ_comm s]
        simp only [Perm.swap]
        by_cases h1 : s = o0
        · simp [h1]
        · simp only [h1, ↓reduceIte]; by_cases h2 : s = o1 <;> simp [h2]
      · -- Other blocks j ≠ iTarget, j ≠ jOther: σSlot is the identity!
        have hstep := h_conj_slot (slotIdx b r j s)
        rw [hσ_rest j s hjt hjo] at hstep
        rw [hstep]
        simp only [u, v, hjt, ↓reduceIte, flipMaskPerm, slotBlock_slotIdx, slotOff_slotIdx]
        by_cases ha : act j = true
        · simp only [ha, ↓reduceIte]
          by_cases h0 : s = o0
          · simp [h0, hσ_rest j o1 hjt hjo]
          · by_cases h1 : s = o1
            · simp [h1, ho01.symm, hσ_rest j o0 hjt hjo]
            · simp [h0, h1, hσ_rest j s hjt hjo]
        · simp [ha, hσ_rest j s hjt hjo]

-- Helper: erase a single slot in f0 and replace its position by a spare w!
def replaceSlot {n m : Nat} (f : Inj n m) (s0 : Fin n) (w : Fin m)
    (hw : ∀ s, f.toFun s ≠ w) : Inj n m where
  toFun s := if s = s0 then w else f.toFun s
  injective a b hab := by
    by_cases ha : a = s0 <;> by_cases hb : b = s0
    · rw [ha, hb]
    · subst ha; simp only [↓reduceIte, hb] at hab; exact False.elim (hw b hab.symm)
    · subst hb; simp only [ha, ↓reduceIte] at hab; exact False.elim (hw a hab)
    · simp only [ha, hb, ↓reduceIte] at hab; exact f.injective a b hab

-- Existence of a negative spare replacement from ErasureZero F + F f0 > 0!
theorem exists_neg_replacement {R : Type} [LinOrdCommRing R] {n k : Nat}
    (F : Inj n (n + k) → R) (hE : ErasureZero F)
    (f0 : Inj n (n + k)) (hf0 : rlt rzero (F f0)) (s0 : Fin n) :
    ∃ (w : Fin (n + k)) (hw : ∀ s, f0.toFun s ≠ w), rlt (F (replaceSlot f0 s0 w hw)) rzero := by
  have hsum := hE s0 f0
  let fib := (Inj.allInjs n (n + k)).filter (agreesOutside s0 f0)
  have hf0_mem : f0 ∈ fib := List.mem_filter.mpr ⟨Inj.mem_allInjs f0, (agreesOutside_iff s0 f0 f0).mpr fun _ _ => rfl⟩
  -- If ALL g ∈ fib satisfied rle rzero (F g), then rsum (fib.map F) > 0 since F f0 > 0!
  have hex_neg : ∃ g ∈ fib, rlt (F g) rzero := by
    by_contra hall
    have hnonneg : ∀ g ∈ fib, rle rzero (F g) := by
      intro g hg
      rcases rlt_trichotomy (F g) rzero with hlt | heq | hgt
      · exact False.elim (hall ⟨g, hg, hlt⟩)
      · exact Or.inr heq.symm
      · exact Or.inl hgt
    -- Split fib at f0 -> rsum = F f0 + rsum rest >= F f0 > 0!
    obtain ⟨pre, post, hsp⟩ := List.append_of_mem hf0_mem
    have hrest_ge : ∀ l : List (Inj n (n + k)), (∀ g ∈ l, rle rzero (F g)) → rle rzero (rsum (l.map F)) := by
      intro l hl
      induction l with
      | nil => exact Or.inr rfl
      | cons a t ih =>
        simp only [List.map_cons, rsum_cons]
        have ha := hl a (List.mem_cons_self ..)
        have ht := ih (fun g hg => hl g (List.mem_cons_of_mem a hg))
        rcases ha with h1 | h1 <;> rcases ht with h2 | h2
        · exact Or.inl (rlt_trans h1 (by simpa [radd_zero] using radd_lt_add_left h2 (F a)))
        · rw [← h2, radd_zero]; exact Or.inl h1
        · rw [← h1, rzero_add]; exact Or.inl h2
        · rw [← h1, ← h2, radd_zero]; exact Or.inr rfl
    have hpre_ge := hrest_ge pre (fun g hg => hnonneg g (hsp ▸ List.mem_append_left _ hg))
    have hpost_ge := hrest_ge post (fun g hg => hnonneg g (hsp ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hg)))
    have hsum_pos : rlt rzero (rsum (fib.map F)) := by
      rw [hsp, List.map_append, List.map_cons, rsum_append, rsum_cons]
      have h1 : rlt rzero (radd (F f0) (rsum (post.map F))) := by
        rcases hpost_ge with hp | hp
        · exact rlt_trans hf0 (by simpa [radd_zero] using radd_lt_add_left hp (F f0))
        · rw [← hp, radd_zero]; exact hf0
      rcases hpre_ge with hp | hp
      · exact rlt_trans hp (by simpa [radd_zero] using radd_lt_add_left h1 (rsum (pre.map F)))
      · rw [← hp, rzero_add]; exact h1
    change rsum (fib.map F) = rzero at hsum
    rw [hsum] at hsum_pos
    exact rlt_irrefl rzero hsum_pos
  obtain ⟨g, hg_mem, hg_neg⟩ := hex_neg
  have hg_ag := (agreesOutside_iff s0 f0 g).mp (List.mem_filter.mp hg_mem).2
  have hne_s0 : g.toFun s0 ≠ f0.toFun s0 := fun heq => by
    have hgf : g = f0 := Inj.ext fun s => by
      by_cases hs : s = s0; subst hs; exact heq; exact hg_ag s hs
    rw [hgf] at hg_neg
    exact rlt_irrefl rzero (rlt_trans hf0 hg_neg)
  have hw : ∀ s, f0.toFun s ≠ g.toFun s0 := fun s hs => by
    by_cases hss : s = s0
    · subst hss; exact hne_s0 hs.symm
    · rw [← hg_ag s hss] at hs; exact hss (g.injective s s0 hs)
  have hrep_eq : replaceSlot f0 s0 (g.toFun s0) hw = g := by
    apply Inj.ext; intro s
    by_cases hs : s = s0
    · subst hs; simp [replaceSlot]
    · simp [replaceSlot, hs, (hg_ag s hs).symm]
  exact ⟨g.toFun s0, hw, hrep_eq.symm ▸ hg_neg⟩

-- STEP 2 OF BLOCKS.MD §3:
-- For ANY negative replacement spare w of slot (i, t0) in f0, G contains ALL 3-cycles on B_i ∪ {w}!
theorem neg_replacement_gives_block_alt {R : Type} [LinOrdCommRing R] {b r k : Nat}
    (hb : b ≥ 2) (hr : r ≥ 3) (hkr : k ≤ r)
    {F : Inj (b * r) (b * r + k) → R} {G : SlotGroup (b * r + k)}
    (hOrb : EvenBlockOrbit (by omega : b ≥ 1) F G)
    (f0 : Inj (b * r) (b * r + k)) (hf0 : rlt rzero (F f0))
    (i : Fin r) (t0 : Fin b) (w : Fin (b * r + k)) (hw : ∀ s, f0.toFun s ≠ w)
    (hneg : rlt (F (replaceSlot f0 (slotIdx b r i t0) w hw)) rzero) :
    HasAll3Cycles G (fun p => ((allFin b).any fun t => decide (f0.toFun (slotIdx b r i t) = p)) || decide (p = w)) := by
  have hb1 : b ≥ 1 := by omega
  let x := f0.toFun (slotIdx b r i t0)
  let U : Fin (b * r + k) → Bool := fun p =>
    ((allFin b).any fun t => decide (f0.toFun (slotIdx b r i t) = p)) || decide (p = w)
  have hxw : x ≠ w := hw (slotIdx b r i t0)
  apply three_cycles_from_star G U x w hxw
  intro y hyU hyx hyw
  -- y ∈ B_i \ {x}, so y = f0 (i, t1) with t1 ≠ t0!
  simp only [U, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, mem_allFin, true_and] at hyU
  have hex_t1 : ∃ t1 : Fin b, f0.toFun (slotIdx b r i t1) = y ∧ t1 ≠ t0 := by
    rcases hyU with ⟨t1, ht1⟩ | heqw
    · exact ⟨t1, ht1, fun h => hyx (by subst h; exact ht1.symm)⟩
    · exact False.elim (hyw heqw)
  obtain ⟨t1, rfl, ht10⟩ := hex_t1
  -- Get pure-flip lift t ∈ G with swap(t0, t1) on block i and some active block jOther ≠ i!
  obtain ⟨t, act, u, v, jO, htG, hact_i, hui, hvi, hjO_ne, hjO_act, huv_ne, ht_sp, ht_occ⟩ :=
    exists_pure_flip_lift hb hr hkr hOrb f0 hf0 i t0 t1 ht10.symm
  -- Flip swap(u jO, v jO) in block jO of replaceSlot f0 (i, t0) w -> becomes POSITIVE!
  let f1 := replaceSlot f0 (slotIdx b r i t0) w hw
  let swO : Perm (b * r) := Perm.swap (slotIdx b r jO (u jO)) (slotIdx b r jO (v jO))
  let f2 := f1.compPerm swO
  have hf2_pos : rlt rzero (F f2) := by
    rw [hOrb.intSwap_neg jO (u jO) (v jO) f1 (huv_ne jO hjO_act)]
    exact rlt_neg_zero_of_lt_zero hneg
  obtain ⟨g, hgG, hgf2⟩ := hOrb.pos_transitive f0 f2 hf0 hf2_pos
  -- Compute commutator (g t g⁻¹) t = threeCycle x w (f0 (i, t1))!
  let c := (g.comp (t.comp g.inv)).comp t
  have hcG : G.mem c = true := G.comp_mem (G.comp_mem hgG (G.comp_mem htG (G.inv_mem hgG))) htG
  -- Helper: action of g on every occupied position f0 (j, s)
  have hg_occ : ∀ j s, g.toFun (f0.toFun (slotIdx b r j s)) = f2.toFun (slotIdx b r j s) := fun j s =>
    congrArg (fun q => q.toFun (slotIdx b r j s)) hgf2
  -- Key: g⁻¹ maps any position outside im(f2) into spares of f0 (where t fixes it)!
  have hg_inv_sp : ∀ p, (∀ s, f2.toFun s ≠ p) → ∀ s, f0.toFun s ≠ g.invFun p := fun p hp s hs => by
    have h1 := congrArg g.toFun hs
    rw [g.right_inv] at h1
    have h2 := congrArg (fun q => q.toFun s) hgf2
    simp only [leftCompPerm] at h2
    exact hp s (h2.symm.trans h1)
  have hx_not_f2 : ∀ s, f2.toFun s ≠ x := by
    intro s hs
    simp only [f2, Inj.compPerm, f1, replaceSlot] at hs
    by_cases hsw : swO.toFun s = slotIdx b r i t0
    · simp only [hsw, ↓reduceIte] at hs; exact hxw hs.symm
    · simp only [hsw, ↓reduceIte] at hs; exact hsw (f0.injective _ _ hs)
  have ht_x : t.toFun x = f0.toFun (slotIdx b r i t1) := by
    simp only [x, ht_occ, hact_i, hui, hvi, ↓reduceIte]
  have ht_y : t.toFun (f0.toFun (slotIdx b r i t1)) = x := by
    simp only [ht_occ, hact_i, hui, hvi, ht10, ↓reduceIte, x]
  have hg_x : g.toFun x = w := by
    rw [hg_occ i t0]
    have hne1 : slotIdx b r i t0 ≠ slotIdx b r jO (u jO) := fun h => hjO_ne (slotIdx_inj h).1.symm
    have hne2 : slotIdx b r i t0 ≠ slotIdx b r jO (v jO) := fun h => hjO_ne (slotIdx_inj h).1.symm
    simp [f2, Inj.compPerm, swO, Perm.swap, hne1, hne2, f1, replaceSlot]
  have hg_y : g.toFun (f0.toFun (slotIdx b r i t1)) = f0.toFun (slotIdx b r i t1) := by
    rw [hg_occ i t1]
    have hne1 : slotIdx b r i t1 ≠ slotIdx b r jO (u jO) := fun h => hjO_ne (slotIdx_inj h).1.symm
    have hne2 : slotIdx b r i t1 ≠ slotIdx b r jO (v jO) := fun h => hjO_ne (slotIdx_inj h).1.symm
    have hne0 : slotIdx b r i t1 ≠ slotIdx b r i t0 := fun h => ht10 (slotIdx_inj h).2
    simp [f2, Inj.compPerm, swO, Perm.swap, hne1, hne2, hne0, f1, replaceSlot]
  have hc_eq : c = threeCycle x w (f0.toFun (slotIdx b r i t1)) := by
    apply Perm.ext; intro p
    have hwy : w ≠ f0.toFun (slotIdx b r i t1) := (hw (slotIdx b r i t1)).symm
    have hxy : x ≠ f0.toFun (slotIdx b r i t1) := fun h => ht10 (slotIdx_inj (f0.injective _ _ h)).2.symm
    by_cases hpx : p = x
    · subst p
      rw [threeCycle_apply_1 hxw hxy hwy]
      change g.toFun (t.toFun (g.invFun (t.toFun x))) = w
      rw [ht_x, ← hg_y, g.left_inv, ht_y, hg_x]
    · by_cases hpw : p = w
      · subst p
        rw [threeCycle_apply_2 hxw]
        change g.toFun (t.toFun (g.invFun (t.toFun w))) = _
        rw [ht_sp w hw, ← hg_x, g.left_inv, ht_x, hg_y]
      · by_cases hpy : p = f0.toFun (slotIdx b r i t1)
        · subst p
          rw [threeCycle_apply_3 hxy hwy]
          change g.toFun (t.toFun (g.invFun (t.toFun _))) = x
          rw [ht_y, ht_sp _ (hg_inv_sp x hx_not_f2), g.right_inv]
        · -- p ∉ {x, w, y}: c fixes p!
          rw [threeCycle_apply_other hpx hpw hpy]
          by_cases hocc : ∃ s : Fin (b * r), f0.toFun s = p
          · obtain ⟨s, rfl⟩ := hocc
            let j := slotBlock hb1 s
            let o := slotOff hb1 s
            have hs_eq : s = slotIdx b r j o := (slotIdx_block_off hb1 s).symm
            rw [hs_eq] at hpx hpy ⊢
            by_cases hji : j = i
            · rw [hji] at hpx hpy ⊢
              have ho0 : o ≠ t0 := fun h => hpx (by rw [h])
              have ho1 : o ≠ t1 := fun h => hpy (by rw [h])
              have hts : t.toFun (f0.toFun (slotIdx b r i o)) = f0.toFun (slotIdx b r i o) := by
                simp [ht_occ, hact_i, hui, hvi, ho0, ho1]
              have hgs : g.toFun (f0.toFun (slotIdx b r i o)) = f0.toFun (slotIdx b r i o) := by
                rw [hg_occ i o]
                have hn1 : slotIdx b r i o ≠ slotIdx b r jO (u jO) := fun h => hjO_ne (slotIdx_inj h).1.symm
                have hn2 : slotIdx b r i o ≠ slotIdx b r jO (v jO) := fun h => hjO_ne (slotIdx_inj h).1.symm
                have hn0 : slotIdx b r i o ≠ slotIdx b r i t0 := fun h => ho0 (slotIdx_inj h).2
                simp [f2, Inj.compPerm, swO, Perm.swap, hn1, hn2, hn0, f1, replaceSlot]
              change g.toFun (t.toFun (g.invFun (t.toFun (f0.toFun (slotIdx b r i o))))) = _
              rw [hts, ← hgs, g.left_inv, hts, hgs]
            · by_cases hjj : j = jO
              · rw [hjj]
                -- On jO: BOTH g and t act as swap(u jO, v jO) -> g t g⁻¹ t = id!
                have hgt_jO : ∀ z : Fin b, g.toFun (f0.toFun (slotIdx b r jO z)) = t.toFun (f0.toFun (slotIdx b r jO z)) := by
                  intro z
                  rw [hg_occ jO z, ht_occ jO z]
                  simp only [hjO_act, ↓reduceIte, f2, Inj.compPerm, swO, Perm.swap, f1, replaceSlot]
                  by_cases hz1 : z = u jO
                  · subst z
                    have hn : slotIdx b r jO (v jO) ≠ slotIdx b r i t0 := fun h => hjO_ne (slotIdx_inj h).1
                    simp [hn]
                  · by_cases hz2 : z = v jO
                    · subst z
                      have hne : slotIdx b r jO (v jO) ≠ slotIdx b r jO (u jO) := fun h => huv_ne jO hjO_act (slotIdx_inj h).2.symm
                      have hn : slotIdx b r jO (u jO) ≠ slotIdx b r i t0 := fun h => hjO_ne (slotIdx_inj h).1
                      simp [hne, hz1, hn]
                    · have h1 : slotIdx b r jO z ≠ slotIdx b r jO (u jO) := fun h => hz1 (slotIdx_inj h).2
                      have h2 : slotIdx b r jO z ≠ slotIdx b r jO (v jO) := fun h => hz2 (slotIdx_inj h).2
                      have hn : slotIdx b r jO z ≠ slotIdx b r i t0 := fun h => hjO_ne (slotIdx_inj h).1
                      simp [h1, h2, hz1, hz2, hn]
                have ht_sq_jO : ∀ z : Fin b, t.toFun (t.toFun (f0.toFun (slotIdx b r jO z))) = f0.toFun (slotIdx b r jO z) := by
                  intro z; rw [ht_occ jO z]
                  simp only [hjO_act, ↓reduceIte]
                  by_cases hz1 : z = u jO
                  · subst z; simp only [↓reduceIte]; rw [ht_occ jO (v jO)]; simp [hjO_act, (huv_ne jO hjO_act).symm]
                  · by_cases hz2 : z = v jO
                    · subst z; simp only [hz1, ↓reduceIte]; rw [ht_occ jO (u jO)]; simp [hjO_act]
                    · simp only [hz1, hz2, ↓reduceIte]; rw [ht_occ jO z]; simp [hjO_act, hz1, hz2]
                have hgt_t : g.toFun (t.toFun (f0.toFun (slotIdx b r jO o))) =
                    t.toFun (t.toFun (f0.toFun (slotIdx b r jO o))) := by
                  rw [ht_occ jO o]; simp only [hjO_act, ↓reduceIte]
                  by_cases hz1 : o = u jO
                  · simp [hz1, hgt_jO (v jO)]
                  · simp only [hz1, ↓reduceIte]
                    by_cases hz2 : o = v jO <;> simp [hz2, hgt_jO]
                change g.toFun (t.toFun (g.invFun (t.toFun (f0.toFun (slotIdx b r jO o))))) = _
                rw [← hgt_jO o, g.left_inv, hgt_t, ht_sq_jO o]
              · -- Block j ≠ i, j ≠ jO: g fixes every position of block j, and t swaps within block j (t² = id)!
                have hgf_j : ∀ z : Fin b, g.toFun (f0.toFun (slotIdx b r j z)) = f0.toFun (slotIdx b r j z) := by
                  intro z; rw [hg_occ j z]
                  have h1 : slotIdx b r j z ≠ slotIdx b r jO (u jO) := fun h => hjj (slotIdx_inj h).1
                  have h2 : slotIdx b r j z ≠ slotIdx b r jO (v jO) := fun h => hjj (slotIdx_inj h).1
                  have h3 : slotIdx b r j z ≠ slotIdx b r i t0 := fun h => hji (slotIdx_inj h).1
                  simp [f2, Inj.compPerm, swO, Perm.swap, h1, h2, h3, f1, replaceSlot]
                change g.toFun (t.toFun (g.invFun (t.toFun (f0.toFun (slotIdx b r j o))))) = _
                rw [ht_occ j o]
                by_cases ha : act j = true
                · simp only [ha, ↓reduceIte]
                  by_cases h1 : o = u j
                  · rw [h1]; simp only [↓reduceIte]
                    rw [← hgf_j (v j), g.left_inv, ht_occ j (v j)]
                    simp only [ha, (huv_ne j ha).symm, ↓reduceIte, hgf_j (u j)]
                  · by_cases h2 : o = v j
                    · rw [h2]; simp only [(huv_ne j ha).symm, ↓reduceIte]
                      rw [← hgf_j (u j), g.left_inv, ht_occ j (u j)]
                      simp only [ha, ↓reduceIte, hgf_j (v j)]
                    · simp only [h1, h2, ↓reduceIte]
                      rw [← hgf_j o, g.left_inv, ht_occ j o]
                      simp only [ha, h1, h2, ↓reduceIte, hgf_j o]
                · simp only [ha, Bool.false_eq_true, ↓reduceIte]
                  rw [← hgf_j o, g.left_inv, ht_occ j o]
                  simp only [ha, Bool.false_eq_true, ↓reduceIte, hgf_j o]
          · -- p is a spare != w: p ∉ im(f0) AND p ∉ im(f2)!
            have hp_sp : ∀ s, f0.toFun s ≠ p := fun s hs => hocc ⟨s, hs⟩
            have hp_not_f2 : ∀ s, f2.toFun s ≠ p := fun s hs => by
              simp only [f2, Inj.compPerm, f1, replaceSlot] at hs
              by_cases hsw : swO.toFun s = slotIdx b r i t0
              · simp only [hsw, ↓reduceIte] at hs; exact hpw hs.symm
              · simp only [hsw, ↓reduceIte] at hs; exact hp_sp _ hs
            simp only [c, Perm.comp, Perm.inv, ht_sp p hp_sp, ht_sp _ (hg_inv_sp p hp_not_f2), g.right_inv]
  rw [← hc_eq]; exact hcG

-- STEP 3 OF BLOCKS.MD §3:
-- For EVEN block size b >= 2, two distinct blocks CANNOT both have negative replacements at the same spare w!
theorem block_neg_spares_disjoint {R : Type} [LinOrdCommRing R] {b r k : Nat}
    (hb : b ≥ 2) (hbeven : b % 2 = 0) (hr : r ≥ 3) (hkr : k ≤ r)
    {F : Inj (b * r) (b * r + k) → R} {G : SlotGroup (b * r + k)}
    (hOrb : EvenBlockOrbit (by omega : b ≥ 1) F G)
    (f0 : Inj (b * r) (b * r + k)) (hf0 : rlt rzero (F f0))
    {i₁ i₂ : Fin r} (hi12 : i₁ ≠ i₂) (t₁ t₂ : Fin b)
    (w : Fin (b * r + k)) (hw : ∀ s, f0.toFun s ≠ w)
    (hneg1 : rlt (F (replaceSlot f0 (slotIdx b r i₁ t₁) w hw)) rzero)
    (hneg2 : rlt (F (replaceSlot f0 (slotIdx b r i₂ t₂) w hw)) rzero) :
    False := by
  have hb1 : b ≥ 1 := by omega
  let U₁ : Fin (b * r + k) → Bool := fun p =>
    ((allFin b).any fun t => decide (f0.toFun (slotIdx b r i₁ t) = p)) || decide (p = w)
  let U₂ : Fin (b * r + k) → Bool := fun p =>
    ((allFin b).any fun t => decide (f0.toFun (slotIdx b r i₂ t) = p)) || decide (p = w)
  have h3_1 : HasAll3Cycles G U₁ := neg_replacement_gives_block_alt hb hr hkr hOrb f0 hf0 i₁ t₁ w hw hneg1
  have h3_2 : HasAll3Cycles G U₂ := neg_replacement_gives_block_alt hb hr hkr hOrb f0 hf0 i₂ t₂ w hw hneg2
  have hcard_U : ∀ i : Fin r, subCard (fun p => ((allFin b).any fun t => decide (f0.toFun (slotIdx b r i t) = p)) || decide (p = w)) ≥ 3 := by
    intro i
    let L := w :: (allFin b).map fun t => f0.toFun (slotIdx b r i t)
    have hnd : L.Nodup := List.nodup_cons.mpr ⟨fun hm => by
      obtain ⟨t, _, ht⟩ := List.mem_map.mp hm; exact hw _ ht,
      nodup_map_on (allFin_nodup b) (fun _ _ _ _ h => (slotIdx_inj (f0.injective _ _ h)).2)⟩
    have hsub : ∀ p ∈ L, p ∈ (allFin (b * r + k)).filter (fun p => ((allFin b).any fun t => decide (f0.toFun (slotIdx b r i t) = p)) || decide (p = w)) := by
      intro p hp
      refine List.mem_filter.mpr ⟨mem_allFin p, ?_⟩
      rcases List.mem_cons.mp hp with rfl | hm
      · simp
      · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hm
        simp [mem_allFin]
    have hle := nodup_length_le_of_subset hnd hsub
    simp only [L, List.length_cons, List.length_map, allFin, List.length_finRange] at hle
    unfold subCard; simp only [allFin]; omega
  have h3_union : HasAll3Cycles G (fun p => U₁ p || U₂ p) :=
    three_cycles_merge_clean G U₁ U₂ h3_1 h3_2 (hcard_U i₁) (hcard_U i₂) w (by simp [U₁]) (by simp [U₂])
  -- Build the position-space whole-block exchange as a product of b (EVEN!) disjoint transpositions!
  let ps : List (Fin (b * r + k) × Fin (b * r + k)) :=
    (allFin b).map fun t => (f0.toFun (slotIdx b r i₁ t), f0.toFun (slotIdx b r i₂ t))
  have hps_len : ps.length % 2 = 0 := by
    simp only [ps, List.length_map, allFin, List.length_finRange]; exact hbeven
  have hps_in : ∀ p ∈ ps, (U₁ p.1 || U₂ p.1) = true ∧ (U₁ p.2 || U₂ p.2) = true ∧ p.1 ≠ p.2 := by
    intro p hp
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hp
    refine ⟨by simp [U₁, mem_allFin], by simp [U₂, mem_allFin],
      fun h => hi12 (slotIdx_inj (f0.injective _ _ h)).1⟩
  have hps_disj : ps.Pairwise fun p q => p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
    unfold ps
    rw [List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp (allFin_nodup b)).imp fun {t₁' t₂'} hne =>
      ⟨fun h => hne (slotIdx_inj (f0.injective _ _ h)).2,
       fun h => hi12 (slotIdx_inj (f0.injective _ _ h)).1,
       fun h => hi12.symm (slotIdx_inj (f0.injective _ _ h)).1,
       fun h => hne (slotIdx_inj (f0.injective _ _ h)).2⟩
  let gSwap := prodSwaps ps
  have hgSwap_G : G.mem gSwap = true := prodSwaps_even_in_G G _ h3_union ps hps_len hps_in hps_disj
  -- Show leftCompPerm gSwap f0 = f0.compPerm (blockSwap hb1 i₁ i₂)!
  have hprod_apply : ∀ (l : List (Fin (b * r + k) × Fin (b * r + k))),
      (∀ p ∈ l, p.1 ≠ p.2) →
      (l.Pairwise fun p q => p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) →
      (∀ p ∈ l, (prodSwaps l).toFun p.1 = p.2 ∧ (prodSwaps l).toFun p.2 = p.1) ∧
      (∀ x, (∀ p ∈ l, x ≠ p.1 ∧ x ≠ p.2) → (prodSwaps l).toFun x = x) := by
    intro l
    induction l with
    | nil => intro _ _; exact ⟨(fun _ h => by cases h), (fun _ _ => rfl)⟩
    | cons p0 tl ih =>
      intro hne hpw
      have ⟨hp0_tl, htl_pw⟩ := List.pairwise_cons.mp hpw
      have ⟨htl_sw, htl_fix⟩ := ih (fun p hp => hne p (List.mem_cons_of_mem _ hp)) htl_pw
      have hp0_ne := hne p0 (List.mem_cons_self ..)
      constructor
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hpt
        · have h1 := htl_fix p.1 (fun q hq => ⟨(hp0_tl q hq).1, (hp0_tl q hq).2.1⟩)
          have h2 := htl_fix p.2 (fun q hq => ⟨(hp0_tl q hq).2.2.1, (hp0_tl q hq).2.2.2⟩)
          simp [prodSwaps, Perm.comp, Perm.swap, h1, h2, hp0_ne.symm]
        · have ⟨hs1, hs2⟩ := htl_sw p hpt
          have hd := hp0_tl p hpt
          simp [prodSwaps, Perm.comp, Perm.swap, hs1, hs2, hd.1.symm, hd.2.1.symm, hd.2.2.1.symm, hd.2.2.2.symm]
      · intro x hx
        have hx0 := hx p0 (List.mem_cons_self ..)
        have hxt := htl_fix x (fun q hq => hx q (List.mem_cons_of_mem _ hq))
        simp [prodSwaps, Perm.comp, Perm.swap, hxt, hx0.1, hx0.2]
  have ⟨hg_sw, hg_fix⟩ := hprod_apply ps (fun p hp => (hps_in p hp).2.2) hps_disj
  have hact_eq : leftCompPerm gSwap f0 = f0.compPerm (blockSwap hb1 i₁ i₂) := by
    apply Inj.ext; intro s
    let j := slotBlock hb1 s
    let t := slotOff hb1 s
    have hs_eq : s = slotIdx b r j t := (slotIdx_block_off hb1 s).symm
    rw [hs_eq]
    simp only [leftCompPerm, Inj.compPerm, blockSwap, slotBlock_slotIdx, slotOff_slotIdx]
    have hpair_mem : (f0.toFun (slotIdx b r i₁ t), f0.toFun (slotIdx b r i₂ t)) ∈ ps :=
      List.mem_map.mpr ⟨t, mem_allFin t, rfl⟩
    by_cases h1 : j = i₁
    · simp only [h1, ↓reduceIte]
      exact (hg_sw _ hpair_mem).1
    · by_cases h2 : j = i₂
      · simp only [h1, ↓reduceIte]
        simp only [h2, ↓reduceIte]
        exact (hg_sw _ hpair_mem).2
      · simp only [h1, h2, ↓reduceIte]
        exact hg_fix _ (fun p hp => by
          obtain ⟨t', _, rfl⟩ := List.mem_map.mp hp
          exact ⟨fun h => h1 (slotIdx_inj (f0.injective _ _ h)).1,
                 fun h => h2 (slotIdx_inj (f0.injective _ _ h)).1⟩)
  -- Contradiction: gSwap ∈ G preserves F(f0) > 0, while blockSwap negates F(f0)!
  have h1 := hOrb.G_preserves gSwap hgSwap_G f0
  rw [hact_eq, hOrb.blkSwap_neg i₁ i₂ f0 hi12] at h1
  have hz := rneg_eq_self_imp_zero h1
  rw [hz] at hf0
  exact rlt_irrefl rzero hf0

/-- **MAIN THEOREM 1 (`Blocks.md` §3 — Private Spares Bound in Even Width):**
    For any even block size `b ≥ 2`, `r ≥ 3` blocks, linearly ordered commutative ring `R`,
    alternating block function `F : Inj (b * r) (b * r + k) → R` with `ErasureZero F`,
    and position group `G ≤ S_{b*r+k}` preserving `F` and acting transitively on `{f | F f > 0}`
    (nonempty): the pool MUST have at least `r` private spares, **`k ≥ r`**! -/
theorem even_width_orbit_k_ge_r {R : Type} [LinOrdCommRing R] {b r k : Nat}
    (hb : b ≥ 2) (hbeven : b % 2 = 0) (hr : r ≥ 3)
    (F : Inj (b * r) (b * r + k) → R) (G : SlotGroup (b * r + k))
    (hOrb : EvenBlockOrbit (by omega : b ≥ 1) F G)
    (hpos : ∃ f0, rlt rzero (F f0)) :
    k ≥ r := by
  by_contra hlt
  have hkr : k ≤ r := by omega
  obtain ⟨f0, hf0⟩ := hpos
  let t0 : Fin b := ⟨0, by omega⟩
  -- For each block i : Fin r, pick a negative replacement spare w(i) for slot (i, 0)!
  let wOf (i : Fin r) : Fin (b * r + k) :=
    Classical.choose (exists_neg_replacement F hOrb.erasure f0 hf0 (slotIdx b r i t0))
  have hw_avoid : ∀ i s, f0.toFun s ≠ wOf i :=
    fun i => Classical.choose (Classical.choose_spec (exists_neg_replacement F hOrb.erasure f0 hf0 (slotIdx b r i t0)))
  have hw_neg : ∀ i, rlt (F (replaceSlot f0 (slotIdx b r i t0) (wOf i) (hw_avoid i))) rzero :=
    fun i => Classical.choose_spec (Classical.choose_spec (exists_neg_replacement F hOrb.erasure f0 hf0 (slotIdx b r i t0)))
  -- wOf is injective by block_neg_spares_disjoint!
  have hw_inj : ∀ i₁ i₂ : Fin r, wOf i₁ = wOf i₂ → i₁ = i₂ := by
    intro i₁ i₂ heq
    by_contra hne
    have hneg2' : rlt (F (replaceSlot f0 (slotIdx b r i₂ t0) (wOf i₁) (hw_avoid i₁))) rzero := by
      have hrep : replaceSlot f0 (slotIdx b r i₂ t0) (wOf i₁) (hw_avoid i₁) =
                  replaceSlot f0 (slotIdx b r i₂ t0) (wOf i₂) (hw_avoid i₂) :=
        Inj.ext fun s => by by_cases h : s = slotIdx b r i₂ t0 <;> simp [replaceSlot, h, heq]
      rw [hrep]; exact hw_neg i₂
    exact block_neg_spares_disjoint hb hbeven hr hkr hOrb f0 hf0 hne t0 t0 (wOf i₁) (hw_avoid i₁) (hw_neg i₁) hneg2'
  -- The image of wOf has size r inside spares (size k), forcing r ≤ k — contradiction!
  let isOcc (p : Fin (b * r + k)) : Bool := (allFin (b * r)).any fun s => decide (f0.toFun s = p)
  let spares := (allFin (b * r + k)).filter fun p => !isOcc p
  have hspares_len : spares.length = k := by
    have h1 := length_filter_add_not isOcc (allFin (b * r + k))
    have hocc_len : ((allFin (b * r + k)).filter isOcc).length = b * r := by
      let L1 := (allFin (b * r)).map f0.toFun
      let L2 := (allFin (b * r + k)).filter isOcc
      have hnd1 := nodup_map_on (allFin_nodup (b * r)) (fun _ _ _ _ hab => f0.injective _ _ hab)
      have hsame : ∀ p, p ∈ L1 ↔ p ∈ L2 := by intro p; simp [L1, L2, isOcc, mem_allFin]
      have ha := nodup_length_le_of_subset hnd1 (fun p hp => (hsame p).mp hp)
      have hb' := nodup_length_le_of_subset ((allFin_nodup _).filter _) (fun p hp => (hsame p).mpr hp)
      simp only [L1, L2, List.length_map, allFin, List.length_finRange] at ha hb' ⊢; omega
    simp only [spares, allFin, List.length_finRange] at h1 ⊢
    simp only [allFin] at hocc_len; omega
  have hnd_w : ((allFin r).map wOf).Nodup := nodup_map_on (allFin_nodup r) (fun _ _ _ _ h => hw_inj _ _ h)
  have hsub_w : ∀ p ∈ (allFin r).map wOf, p ∈ spares := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    refine List.mem_filter.mpr ⟨mem_allFin _, ?_⟩
    simp only [Bool.not_eq_true', isOcc, List.any_eq_false]
    intro s _; simp [hw_avoid i s]
  have hle := nodup_length_le_of_subset hnd_w hsub_w
  simp only [List.length_map, allFin, List.length_finRange, hspares_len] at hle
  omega

-- ============================================================================
-- Section 9: Exact Bin Rigidity at Equality (k = r) & Concrete Int Theorems
-- ============================================================================

-- Helper: list-of-moved-points induction — every permutation is a product of transpositions
theorem perm_ind_swaps {n : Nat} (P : Perm n → Prop)
    (hid : P (Perm.id n))
    (hstep : ∀ (σ : Perm n) (a b : Fin n), a ≠ b → P σ → P ((Perm.swap a b).comp σ)) :
    ∀ σ : Perm n, P σ := by
  intro σ
  induction hm : ((allFin n).filter fun x => decide (σ.toFun x ≠ x)).length using Nat.strongRecOn generalizing σ with
  | ind m ih =>
    cases hfil : (allFin n).filter (fun x => decide (σ.toFun x ≠ x)) with
    | nil =>
      have heq : σ = Perm.id n := by
        apply Perm.ext; intro x
        by_contra hne
        have hmem : x ∈ (allFin n).filter (fun x => decide (σ.toFun x ≠ x)) :=
          List.mem_filter.mpr ⟨mem_allFin x, decide_eq_true hne⟩
        rw [hfil] at hmem; cases hmem
      rw [heq]; exact hid
    | cons a tl =>
      have ha_mem : a ∈ (allFin n).filter (fun x => decide (σ.toFun x ≠ x)) := by
        rw [hfil]; exact List.mem_cons_self ..
      have ha_mv : σ.toFun a ≠ a := of_decide_eq_true (List.mem_filter.mp ha_mem).2
      let b := σ.toFun a
      have hab : a ≠ b := ha_mv.symm
      have hb_mv : σ.toFun b ≠ b := fun h => hab (σ.inj h.symm)
      let τ := (Perm.swap a b).comp σ
      have hτ_a : τ.toFun a = a := by simp [τ, Perm.comp, Perm.swap, b, hab.symm]
      have hτ_sub : ∀ x ∈ (allFin n).filter (fun x => decide (τ.toFun x ≠ x)),
          x ∈ ((allFin n).filter (fun x => decide (σ.toFun x ≠ x))).filter (fun x => decide (x ≠ a)) := by
        intro x hx
        have hx_mv : τ.toFun x ≠ x := of_decide_eq_true (List.mem_filter.mp hx).2
        have hxa : x ≠ a := fun h => hx_mv (h ▸ hτ_a)
        have hx_σ : σ.toFun x ≠ x := by
          intro hfix
          have hxb : x ≠ b := fun h => hb_mv (h ▸ hfix)
          exact hx_mv (by simp [τ, Perm.comp, hfix, Perm.swap, hxa, hxb])
        exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem_allFin x, decide_eq_true hx_σ⟩, decide_eq_true hxa⟩
      have hlt : ((allFin n).filter fun x => decide (τ.toFun x ≠ x)).length < m := by
        have hle := nodup_length_le_of_subset ((allFin_nodup n).filter _) hτ_sub
        have hdrop : (((allFin n).filter fun x => decide (σ.toFun x ≠ x)).filter fun x => decide (x ≠ a)).length < m := by
          rw [← hm, hfil, List.filter_cons]
          have hdec : decide (a ≠ a) = false := by simp
          rw [hdec]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hsub_tl : ∀ x ∈ tl.filter (fun x => decide (x ≠ a)), x ∈ tl :=
            fun x hx => (List.mem_filter.mp hx).1
          have hnd_tl : (a :: tl).Nodup := hfil ▸ ((allFin_nodup n).filter _)
          have hle2 := nodup_length_le_of_subset ((List.nodup_cons.mp hnd_tl).2.filter _) hsub_tl
          simp only [List.length_cons]; omega
        omega
      have hPτ : P τ := ih _ hlt τ rfl
      have hσ_eq : σ = (Perm.swap a b).comp τ := by
        apply Perm.ext; intro x
        simp only [τ, Perm.comp]
        exact ((Perm.swap a b).left_inv (σ.toFun x)).symm
      rw [hσ_eq]
      exact hstep τ a b hab hPτ

-- Sign of a threeCycle is +1
theorem Perm.sgn_threeCycle {N : Nat} {a b c : Fin N} (hab : a ≠ b) (hac : a ≠ c) :
    Perm.sgn (threeCycle a b c) = 1 := by
  unfold threeCycle
  rw [Perm.sgn_comp, Perm.sgn_swap hac, Perm.sgn_swap hab]
  rfl

-- Every even permutation supported on U belongs to G whenever HasAll3Cycles G U!
theorem perm_even_in_G_of_hasAll3Cycles {N : Nat} (G : SlotGroup N) (U : Fin N → Bool)
    (h3 : HasAll3Cycles G U) :
    ∀ σ : Perm N, (∀ x, U x = false → σ.toFun x = x) → Perm.sgn σ = 1 → G.mem σ = true := by
  intro σ
  induction hm : ((allFin N).filter fun x => decide (σ.toFun x ≠ x)).length using Nat.strongRecOn generalizing σ with
  | ind m ih =>
    intro hsupp hsgn
    let mv := (allFin N).filter fun x => decide (σ.toFun x ≠ x)
    have hmv_nd : mv.Nodup := (allFin_nodup N).filter _
    have hmv_in_U : ∀ x, σ.toFun x ≠ x → U x = true := by
      intro x hne
      cases hU : U x
      · exact False.elim (hne (hsupp x hU))
      · rfl
    cases hmv_eq : mv with
    | nil =>
      have heq : σ = Perm.id N := by
        apply Perm.ext; intro x
        by_contra hne
        have hmem : x ∈ mv := List.mem_filter.mpr ⟨mem_allFin x, decide_eq_true hne⟩
        rw [hmv_eq] at hmem; cases hmem
      rw [heq]; exact G.id_mem
    | cons a tl =>
      have ha_mem : a ∈ mv := by rw [hmv_eq]; exact List.mem_cons_self ..
      have ha_mv : σ.toFun a ≠ a := of_decide_eq_true (List.mem_filter.mp ha_mem).2
      let b := σ.toFun a
      have hab : a ≠ b := ha_mv.symm
      have hb_mv : σ.toFun b ≠ b := fun h => hab (σ.inj h.symm)
      have hb_mem : b ∈ mv := List.mem_filter.mpr ⟨mem_allFin b, decide_eq_true hb_mv⟩
      -- Check whether there is a third moved point c ∉ {a, b}!
      let mv3 := mv.filter fun x => decide (x ≠ a) && decide (x ≠ b)
      cases hmv3 : mv3 with
      | nil =>
        -- Only {a, b} are moved, so σ = Perm.swap a b, contradicting Perm.sgn σ = 1!
        have hσ_b : σ.toFun b = a := by
          by_contra hne
          have hne_b : σ.toFun b ≠ b := hb_mv
          have hmem3 : σ.toFun b ∈ mv3 := by
            refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem_allFin _, decide_eq_true ?_⟩, ?_⟩
            · exact fun h => hne_b (σ.inj h)
            · simp [hne, hne_b]
          rw [hmv3] at hmem3; cases hmem3
        have hσ_sw : σ = Perm.swap a b := by
          apply Perm.ext; intro x
          by_cases hxa : x = a
          · subst x; simp [Perm.swap, b]
          · by_cases hxb : x = b
            · subst x; simp [Perm.swap, hab.symm, hσ_b]
            · have hfix : σ.toFun x = x := by
                by_contra hne
                have hmem3 : x ∈ mv3 :=
                  List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem_allFin x, decide_eq_true hne⟩, by simp [hxa, hxb]⟩
                rw [hmv3] at hmem3; cases hmem3
              simp [Perm.swap, hxa, hxb, hfix]
        rw [hσ_sw, Perm.sgn_swap hab] at hsgn
        omega
      | cons c tl3 =>
        have hc_mem3 : c ∈ mv3 := by rw [hmv3]; exact List.mem_cons_self ..
        have hc_mv : σ.toFun c ≠ c := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hc_mem3).1).2
        have hcab := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hc_mem3).2
        have hca : c ≠ a := of_decide_eq_true hcab.1
        have hcb : c ≠ b := of_decide_eq_true hcab.2
        let γ := threeCycle b a c
        have hγ_G : G.mem γ = true :=
          h3 b a c (hmv_in_U b hb_mv) (hmv_in_U a ha_mv) (hmv_in_U c hc_mv) hab.symm hcb.symm hca.symm
        let τ := γ.comp σ
        have hτ_a : τ.toFun a = a := by
          change γ.toFun b = a
          exact threeCycle_apply_1 hab.symm hcb.symm hca.symm
        have hτ_fix_of : ∀ x, σ.toFun x = x → τ.toFun x = x := by
          intro x hx
          have h1 : x ≠ b := fun h => hb_mv (h ▸ hx)
          have h2 : x ≠ a := fun h => ha_mv (h ▸ hx)
          have h3' : x ≠ c := fun h => hc_mv (h ▸ hx)
          simp only [τ, Perm.comp, hx]
          exact threeCycle_apply_other h1 h2 h3'
        have hτ_supp : ∀ x, U x = false → τ.toFun x = x := fun x hx => hτ_fix_of x (hsupp x hx)
        have hτ_sgn : Perm.sgn τ = 1 := by
          simp only [τ, γ, Perm.sgn_comp, Perm.sgn_threeCycle hab.symm hcb.symm, hsgn]; rfl
        have hτ_sub : ∀ x ∈ (allFin N).filter (fun x => decide (τ.toFun x ≠ x)),
            x ∈ mv.filter (fun x => decide (x ≠ a)) := by
          intro x hx
          have hx_mv : τ.toFun x ≠ x := of_decide_eq_true (List.mem_filter.mp hx).2
          have hxa : x ≠ a := fun h => hx_mv (h ▸ hτ_a)
          have hx_σ : σ.toFun x ≠ x := fun h => hx_mv (hτ_fix_of x h)
          exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem_allFin x, decide_eq_true hx_σ⟩, decide_eq_true hxa⟩
        have hlt : ((allFin N).filter fun x => decide (τ.toFun x ≠ x)).length < m := by
          have hle := nodup_length_le_of_subset ((allFin_nodup N).filter _) hτ_sub
          have hdrop : (mv.filter fun x => decide (x ≠ a)).length < m := by
            have hm' : mv.length = m := hm
            rw [← hm', hmv_eq, List.filter_cons]
            have hdec : decide (a ≠ a) = false := by simp
            rw [hdec]; simp only [Bool.false_eq_true, ↓reduceIte]
            have hnd_tl : (a :: tl).Nodup := hmv_eq ▸ hmv_nd
            have hsub_tl : ∀ x ∈ tl.filter (fun x => decide (x ≠ a)), x ∈ tl :=
              fun x hx => (List.mem_filter.mp hx).1
            have hle2 := nodup_length_le_of_subset ((List.nodup_cons.mp hnd_tl).2.filter _) hsub_tl
            simp only [List.length_cons]; omega
          omega
        have hτ_G : G.mem τ = true := ih _ hlt τ rfl hτ_supp hτ_sgn
        have hσ_eq : σ = γ.inv.comp τ := by
          apply Perm.ext; intro x; simp [τ, Perm.comp, Perm.inv, γ.left_inv]
        rw [hσ_eq]
        exact G.comp_mem (G.inv_mem hγ_G) hτ_G

-- Sign of a product of transpositions
theorem prodSwaps_sgn {N : Nat} : ∀ (l : List (Fin N × Fin N)),
    (∀ p ∈ l, p.1 ≠ p.2) →
    Perm.sgn (prodSwaps l) = if l.length % 2 = 0 then 1 else -1 := by
  intro l
  induction l with
  | nil => intro _; exact Perm.sgn_id N
  | cons p tl ih =>
    intro hne
    simp only [prodSwaps, Perm.sgn_comp, Perm.sgn_swap (hne p (List.mem_cons_self ..)),
      ih (fun q hq => hne q (List.mem_cons_of_mem _ hq)), List.length_cons]
    by_cases h : tl.length % 2 = 0
    · have h1 : (tl.length + 1) % 2 ≠ 0 := by omega
      simp [h, h1]
    · have h1 : (tl.length + 1) % 2 = 0 := by omega
      simp [h, h1]

-- Apply prodSwaps to disjoint pairs
theorem prodSwaps_apply {N : Nat} : ∀ (l : List (Fin N × Fin N)),
    (∀ p ∈ l, p.1 ≠ p.2) →
    (l.Pairwise fun p q => p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) →
    (∀ p ∈ l, (prodSwaps l).toFun p.1 = p.2 ∧ (prodSwaps l).toFun p.2 = p.1) ∧
    (∀ x, (∀ p ∈ l, x ≠ p.1 ∧ x ≠ p.2) → (prodSwaps l).toFun x = x) := by
  intro l
  induction l with
  | nil => intro _ _; exact ⟨(fun _ h => by cases h), (fun _ _ => rfl)⟩
  | cons p0 tl ih =>
    intro hne hpw
    have ⟨hp0_tl, htl_pw⟩ := List.pairwise_cons.mp hpw
    have ⟨htl_sw, htl_fix⟩ := ih (fun p hp => hne p (List.mem_cons_of_mem _ hp)) htl_pw
    have hp0_ne := hne p0 (List.mem_cons_self ..)
    constructor
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hpt
      · have h1 := htl_fix p.1 (fun q hq => ⟨(hp0_tl q hq).1, (hp0_tl q hq).2.1⟩)
        have h2 := htl_fix p.2 (fun q hq => ⟨(hp0_tl q hq).2.2.1, (hp0_tl q hq).2.2.2⟩)
        simp [prodSwaps, Perm.comp, Perm.swap, h1, h2, hp0_ne.symm]
      · have ⟨hs1, hs2⟩ := htl_sw p hpt
        have hd := hp0_tl p hpt
        simp [prodSwaps, Perm.comp, Perm.swap, hs1, hs2, hd.1.symm, hd.2.1.symm, hd.2.2.1.symm, hd.2.2.2.symm]
    · intro x hx
      have hx0 := hx p0 (List.mem_cons_self ..)
      have hxt := htl_fix x (fun q hq => hx q (List.mem_cons_of_mem _ hq))
      simp [prodSwaps, Perm.comp, Perm.swap, hxt, hx0.1, hx0.2]

-- Reusable obstruction: HasAll3Cycles G U CANNOT contain all of two distinct blocks B_{i1}, B_{i2} when b is even!
theorem block_swap_impossible_from_three_cycles {R : Type} [LinOrdCommRing R] {b r k : Nat}
    (hb : b ≥ 2) (hbeven : b % 2 = 0)
    {F : Inj (b * r) (b * r + k) → R} {G : SlotGroup (b * r + k)}
    (hOrb : EvenBlockOrbit (by omega : b ≥ 1) F G)
    (f0 : Inj (b * r) (b * r + k)) (hf0 : rlt rzero (F f0))
    (U : Fin (b * r + k) → Bool) (h3U : HasAll3Cycles G U)
    {i₁ i₂ : Fin r} (hi12 : i₁ ≠ i₂)
    (hU1 : ∀ t : Fin b, U (f0.toFun (slotIdx b r i₁ t)) = true)
    (hU2 : ∀ t : Fin b, U (f0.toFun (slotIdx b r i₂ t)) = true) :
    False := by
  have hb1 : b ≥ 1 := by omega
  let ps : List (Fin (b * r + k) × Fin (b * r + k)) :=
    (allFin b).map fun t => (f0.toFun (slotIdx b r i₁ t), f0.toFun (slotIdx b r i₂ t))
  have hps_len : ps.length % 2 = 0 := by
    simp only [ps, List.length_map, allFin, List.length_finRange]; exact hbeven
  have hps_in : ∀ p ∈ ps, U p.1 = true ∧ U p.2 = true ∧ p.1 ≠ p.2 := by
    intro p hp
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨hU1 t, hU2 t, fun h => hi12 (slotIdx_inj (f0.injective _ _ h)).1⟩
  have hps_disj : ps.Pairwise fun p q => p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
    unfold ps; rw [List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp (allFin_nodup b)).imp fun {t₁' t₂'} hne =>
      ⟨fun h => hne (slotIdx_inj (f0.injective _ _ h)).2,
       fun h => hi12 (slotIdx_inj (f0.injective _ _ h)).1,
       fun h => hi12.symm (slotIdx_inj (f0.injective _ _ h)).1,
       fun h => hne (slotIdx_inj (f0.injective _ _ h)).2⟩
  let gSwap := prodSwaps ps
  have hgSwap_G : G.mem gSwap = true := prodSwaps_even_in_G G U h3U ps hps_len hps_in hps_disj
  have ⟨hg_sw, hg_fix⟩ := prodSwaps_apply ps (fun p hp => (hps_in p hp).2.2) hps_disj
  have hact_eq : leftCompPerm gSwap f0 = f0.compPerm (blockSwap hb1 i₁ i₂) := by
    apply Inj.ext; intro s
    let j := slotBlock hb1 s
    let t := slotOff hb1 s
    have hs_eq : s = slotIdx b r j t := (slotIdx_block_off hb1 s).symm
    rw [hs_eq]
    simp only [leftCompPerm, Inj.compPerm, blockSwap, slotBlock_slotIdx, slotOff_slotIdx]
    have hpair_mem : (f0.toFun (slotIdx b r i₁ t), f0.toFun (slotIdx b r i₂ t)) ∈ ps :=
      List.mem_map.mpr ⟨t, mem_allFin t, rfl⟩
    by_cases h1 : j = i₁
    · simp only [h1, ↓reduceIte]; exact (hg_sw _ hpair_mem).1
    · by_cases h2 : j = i₂
      · simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]; exact (hg_sw _ hpair_mem).2
      · simp only [h1, h2, ↓reduceIte]
        exact hg_fix _ (fun p hp => by
          obtain ⟨t', _, rfl⟩ := List.mem_map.mp hp
          exact ⟨fun h => h1 (slotIdx_inj (f0.injective _ _ h)).1,
                 fun h => h2 (slotIdx_inj (f0.injective _ _ h)).1⟩)
  have h1 := hOrb.G_preserves gSwap hgSwap_G f0
  rw [hact_eq, hOrb.blkSwap_neg i₁ i₂ f0 hi12] at h1
  have hz := rneg_eq_self_imp_zero h1
  rw [hz] at hf0
  exact rlt_irrefl rzero hf0

-- One 3-cycle (a b c) ∈ G generates HasAll3Cycles on {a, b, c}!
theorem hasAll3Cycles_triple {N : Nat} (G : SlotGroup N) {a b c : Fin N}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hmem : G.mem (threeCycle a b c) = true) :
    HasAll3Cycles G (fun p => decide (p = a) || decide (p = b) || decide (p = c)) := by
  have hinv : G.mem (threeCycle a c b) = true := by
    have h := G.inv_mem hmem; rw [threeCycle_inv hab hac hbc] at h; exact h
  intro x y z hx hy hz hxy hxz hyz
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hx hy hz
  rcases hx with (rfl | rfl) | rfl <;> rcases hy with (rfl | rfl) | rfl <;> rcases hz with (rfl | rfl) | rfl
  all_goals try exact False.elim (hxy rfl)
  all_goals try exact False.elim (hxz rfl)
  all_goals try exact False.elim (hyz rfl)
  · exact hmem
  · exact hinv
  · rw [threeCycle_rot hxy hxz hyz]; exact hinv
  · rw [threeCycle_rot hxy hxz hyz, threeCycle_rot hyz hxy.symm hxz.symm]; exact hmem
  · rw [threeCycle_rot hxy hxz hyz]; exact hmem
  · rw [threeCycle_rot hxy hxz hyz, threeCycle_rot hyz hxy.symm hxz.symm]; exact hinv

-- Predicate: an injection f : Inj (b * r) (b * r + r) respects a bin partition binOf : Fin (b * r + r) → Fin r
def RespectsBins {b r : Nat} (binOf : Fin (b * r + r) → Fin r)
    (f : Inj (b * r) (b * r + r)) : Prop :=
  ∃ π : Perm r, ∀ (i : Fin r) (t : Fin b), binOf (f.toFun (slotIdx b r i t)) = π.toFun i

-- Helper: permuting the mask by a bijection π : Perm r preserves evenParity!
theorem evenParity_comp_perm {r : Nat} (m : Fin r → Bool) (π : Perm r) :
    evenParity (fun i => m (π.toFun i)) = evenParity m := by
  let L1 := ((allFin r).filter fun i => m (π.toFun i)).map π.toFun
  let L2 := (allFin r).filter m
  have hnd1 : L1.Nodup := nodup_map_on ((allFin_nodup r).filter _) (fun _ _ _ _ h => π.inj h)
  have hsame : ∀ j, j ∈ L1 ↔ j ∈ L2 := by
    intro j
    constructor
    · intro hj
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
      exact List.mem_filter.mpr ⟨mem_allFin _, (List.mem_filter.mp hi).2⟩
    · intro hj
      have hmj : m j = true := (List.mem_filter.mp hj).2
      refine List.mem_map.mpr ⟨π.invFun j, List.mem_filter.mpr ⟨mem_allFin _, ?_⟩, π.right_inv j⟩
      rw [π.right_inv]; exact hmj
  have hle1 := nodup_length_le_of_subset hnd1 (fun j hj => (hsame j).mp hj)
  have hle2 := nodup_length_le_of_subset ((allFin_nodup r).filter _) (fun j hj => (hsame j).mpr hj)
  simp only [L1, L2, List.length_map] at hle1 hle2
  have heq : ((allFin r).filter fun i => m (π.toFun i)).length = ((allFin r).filter m).length := by omega
  simp only [evenParity, heq]

/-- **MAIN THEOREM 2 (`Blocks.md` §3 Step 4 — Exact Bin Rigidity at Equality `k = r`):**
    At equality `k = r` (with even `b ≥ 2`, `r ≥ 3`, and `F f0 > 0`), there is a canonical
    partition `binOf : Fin (b * r + r) → Fin r` of the `b * r + r` positions into `r` bins
    of exact size `b + 1` (each block `B_i` of `f0` paired with its unique private spare `wOf i`)
    such that:
      1. Every bin has exact size `b + 1`.
      2. Every slot `(i, t)` of `f0` lies in bin `i`.
      3. Every `g ∈ G` preserves the bin partition (inducing a block permutation `π : Perm r`).
      4. Every `f` NOT respecting the bin partition satisfies `F f = 0`.
      5. Every `f` respecting the bin partition extends UNIQUELY to a bin-preserving permutation
         `g : Perm (b * r + r)` with `leftCompPerm g f0 = f`, and **`F f = sgn(g) · F f0`**.
      6. Consequently, `F f ≠ 0 ↔ RespectsBins binOf f`! -/
theorem even_width_orbit_exact_rigidity {R : Type} [LinOrdCommRing R] {b r : Nat}
    (hb : b ≥ 2) (hbeven : b % 2 = 0) (hr : r ≥ 3)
    (F : Inj (b * r) (b * r + r) → R) (G : SlotGroup (b * r + r))
    (hOrb : EvenBlockOrbit (by omega : b ≥ 1) F G)
    (f0 : Inj (b * r) (b * r + r)) (hf0 : rlt rzero (F f0)) :
    ∃ binOf : Fin (b * r + r) → Fin r,
      (∀ i : Fin r, subCard (fun p => decide (binOf p = i)) = b + 1) ∧
      (∀ (i : Fin r) (t : Fin b), binOf (f0.toFun (slotIdx b r i t)) = i) ∧
      (∀ g : Perm (b * r + r), G.mem g = true →
        ∃ π : Perm r, ∀ p : Fin (b * r + r), binOf (g.toFun p) = π.toFun (binOf p)) ∧
      (∀ f : Inj (b * r) (b * r + r), ¬ RespectsBins binOf f → F f = rzero) ∧
      (∀ f : Inj (b * r) (b * r + r), RespectsBins binOf f →
        ∃ g : Perm (b * r + r),
          (∃ π : Perm r, ∀ p, binOf (g.toFun p) = π.toFun (binOf p)) ∧
          leftCompPerm g f0 = f ∧
          F f = rmul (rInt (Perm.sgn g)) (F f0) ∧
          (∀ g' : Perm (b * r + r),
            (∃ π' : Perm r, ∀ p, binOf (g'.toFun p) = π'.toFun (binOf p)) →
            leftCompPerm g' f0 = f → g' = g)) ∧
      (∀ f : Inj (b * r) (b * r + r), F f ≠ rzero ↔ RespectsBins binOf f) := by
  have hb1 : b ≥ 1 := by omega
  have hkr : r ≤ r := Nat.le_refl r
  let o0 : Fin b := ⟨0, by omega⟩
  let o1 : Fin b := ⟨1, by omega⟩
  have ho01 : o0 ≠ o1 := fun h => by have := congrArg Fin.val h; simp [o0, o1] at this
  let i0 : Fin r := ⟨0, by omega⟩
  -- 1. Canonical private spare map wOf : Fin r → Fin (b * r + r)
  let wOf (i : Fin r) : Fin (b * r + r) :=
    Classical.choose (exists_neg_replacement F hOrb.erasure f0 hf0 (slotIdx b r i o0))
  have hw_avoid : ∀ i s, f0.toFun s ≠ wOf i :=
    fun i => Classical.choose (Classical.choose_spec (exists_neg_replacement F hOrb.erasure f0 hf0 (slotIdx b r i o0)))
  have hw_neg : ∀ i, rlt (F (replaceSlot f0 (slotIdx b r i o0) (wOf i) (hw_avoid i))) rzero :=
    fun i => Classical.choose_spec (Classical.choose_spec (exists_neg_replacement F hOrb.erasure f0 hf0 (slotIdx b r i o0)))
  have hw_inj : ∀ i₁ i₂ : Fin r, wOf i₁ = wOf i₂ → i₁ = i₂ := by
    intro i₁ i₂ heq
    by_contra hne
    have hneg2' : rlt (F (replaceSlot f0 (slotIdx b r i₂ o0) (wOf i₁) (hw_avoid i₁))) rzero := by
      have hrep : replaceSlot f0 (slotIdx b r i₂ o0) (wOf i₁) (hw_avoid i₁) =
                  replaceSlot f0 (slotIdx b r i₂ o0) (wOf i₂) (hw_avoid i₂) :=
        Inj.ext fun s => by by_cases h : s = slotIdx b r i₂ o0 <;> simp [replaceSlot, h, heq]
      rw [hrep]; exact hw_neg i₂
    exact block_neg_spares_disjoint hb hbeven hr hkr hOrb f0 hf0 hne o0 o0 (wOf i₁) (hw_avoid i₁) (hw_neg i₁) hneg2'
  -- At equality k = r, wOf bijects Fin r onto ALL spares of f0!
  let isOcc (p : Fin (b * r + r)) : Bool := (allFin (b * r)).any fun s => decide (f0.toFun s = p)
  have hisOcc_iff : ∀ p, isOcc p = true ↔ ∃ s, f0.toFun s = p := by intro p; simp [isOcc, mem_allFin]
  let spares := (allFin (b * r + r)).filter fun p => !isOcc p
  have hspares_len : spares.length = r := by
    have h1 := length_filter_add_not isOcc (allFin (b * r + r))
    have hocc_len : ((allFin (b * r + r)).filter isOcc).length = b * r := by
      let L1 := (allFin (b * r)).map f0.toFun
      let L2 := (allFin (b * r + r)).filter isOcc
      have hnd1 := nodup_map_on (allFin_nodup (b * r)) (fun _ _ _ _ hab => f0.injective _ _ hab)
      have hsame : ∀ p, p ∈ L1 ↔ p ∈ L2 := by intro p; simp [L1, L2, hisOcc_iff, mem_allFin]
      have ha := nodup_length_le_of_subset hnd1 (fun p hp => (hsame p).mp hp)
      have hb' := nodup_length_le_of_subset ((allFin_nodup _).filter _) (fun p hp => (hsame p).mpr hp)
      simp only [L1, L2, List.length_map, allFin, List.length_finRange] at ha hb' ⊢; omega
    simp only [spares, allFin, List.length_finRange] at h1 ⊢
    simp only [allFin] at hocc_len; omega
  have hw_surj_spare : ∀ p : Fin (b * r + r), (∀ s, f0.toFun s ≠ p) → ∃ i : Fin r, wOf i = p := by
    intro p hp
    by_contra hnone
    have hp_sp : p ∈ spares := by
      refine List.mem_filter.mpr ⟨mem_allFin p, ?_⟩
      simp only [Bool.not_eq_true', isOcc, List.any_eq_false]
      intro s _; simp [hp s]
    let L := p :: (allFin r).map wOf
    have hnd : L.Nodup := List.nodup_cons.mpr ⟨fun hm => by
      obtain ⟨i, _, hi⟩ := List.mem_map.mp hm; exact hnone ⟨i, hi⟩,
      nodup_map_on (allFin_nodup r) (fun _ _ _ _ h => hw_inj _ _ h)⟩
    have hsub : ∀ q ∈ L, q ∈ spares := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hm
      · exact hp_sp
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
        refine List.mem_filter.mpr ⟨mem_allFin _, ?_⟩
        simp only [Bool.not_eq_true', isOcc, List.any_eq_false]
        intro s _; simp [hw_avoid i s]
    have hle := nodup_length_le_of_subset hnd hsub
    simp only [L, List.length_cons, List.length_map, allFin, List.length_finRange, hspares_len] at hle
    omega
  -- 2. Define binPred i and canonical binOf : Fin (b * r + r) → Fin r!
  let binPred (i : Fin r) (p : Fin (b * r + r)) : Bool :=
    ((allFin b).any fun t => decide (f0.toFun (slotIdx b r i t) = p)) || decide (p = wOf i)
  have hbin_exists : ∀ p : Fin (b * r + r), ∃ i : Fin r, binPred i p = true := by
    intro p
    by_cases hocc : ∃ s : Fin (b * r), f0.toFun s = p
    · obtain ⟨s, rfl⟩ := hocc
      refine ⟨slotBlock hb1 s, ?_⟩
      simp only [binPred, Bool.or_eq_true, List.any_eq_true, mem_allFin, true_and, decide_eq_true_eq]
      exact Or.inl ⟨slotOff hb1 s, by rw [slotIdx_block_off]⟩
    · obtain ⟨i, hi⟩ := hw_surj_spare p (fun s hs => hocc ⟨s, hs⟩)
      exact ⟨i, by simp [binPred, hi]⟩
  have hbin_uniq : ∀ p i₁ i₂, binPred i₁ p = true → binPred i₂ p = true → i₁ = i₂ := by
    intro p i₁ i₂ h1 h2
    simp only [binPred, Bool.or_eq_true, List.any_eq_true, mem_allFin, true_and, decide_eq_true_eq] at h1 h2
    rcases h1 with ⟨t₁, ht1⟩ | rfl <;> rcases h2 with ⟨t₂, ht2⟩ | h2'
    · exact (slotIdx_inj (f0.injective _ _ (ht1.trans ht2.symm))).1
    · exact False.elim (hw_avoid i₂ (slotIdx b r i₁ t₁) (ht1.trans h2'))
    · exact False.elim (hw_avoid i₁ (slotIdx b r i₂ t₂) ht2)
    · exact hw_inj i₁ i₂ h2'
  let binOf (p : Fin (b * r + r)) : Fin r := Classical.choose (hbin_exists p)
  have hbinOf_spec : ∀ p, binPred (binOf p) p = true := fun p => Classical.choose_spec (hbin_exists p)
  have hbinPred_iff : ∀ i p, binPred i p = true ↔ binOf p = i := by
    intro i p
    constructor
    · intro h; exact hbin_uniq p (binOf p) i (hbinOf_spec p) h
    · intro h; rw [← h]; exact hbinOf_spec p
  have hbinOf_f0 : ∀ (i : Fin r) (t : Fin b), binOf (f0.toFun (slotIdx b r i t)) = i := by
    intro i t
    exact (hbinPred_iff i _).mp (by simp [binPred, mem_allFin])
  have hbinOf_wOf : ∀ i : Fin r, binOf (wOf i) = i := by
    intro i
    exact (hbinPred_iff i _).mp (by simp [binPred])
  -- Exact bin size = b + 1 (and hence >= 3)
  have hbin_card : ∀ i : Fin r, subCard (fun p => decide (binOf p = i)) = b + 1 := by
    intro i
    let L1 := wOf i :: (allFin b).map fun t => f0.toFun (slotIdx b r i t)
    let L2 := (allFin (b * r + r)).filter fun p => decide (binOf p = i)
    have hnd1 : L1.Nodup := List.nodup_cons.mpr ⟨fun hm => by
      obtain ⟨t, _, ht⟩ := List.mem_map.mp hm; exact hw_avoid i _ ht,
      nodup_map_on (allFin_nodup b) (fun _ _ _ _ h => (slotIdx_inj (f0.injective _ _ h)).2)⟩
    have hsame : ∀ p, p ∈ L1 ↔ p ∈ L2 := by
      intro p
      simp only [L1, L2, List.mem_cons, List.mem_map, mem_allFin, true_and, List.mem_filter, decide_eq_true_eq]
      rw [← hbinPred_iff i p]
      simp only [binPred, Bool.or_eq_true, List.any_eq_true, mem_allFin, true_and, decide_eq_true_eq]
      exact Or.comm
    have ha := nodup_length_le_of_subset hnd1 (fun p hp => (hsame p).mp hp)
    have hb' := nodup_length_le_of_subset ((allFin_nodup _).filter _) (fun p hp => (hsame p).mpr hp)
    simp only [L1, L2, List.length_cons, List.length_map, allFin, List.length_finRange] at ha hb'
    unfold subCard; simp only [allFin]; omega
  -- Every bin has HasAll3Cycles G (binPred i)
  have h3_bin : ∀ i : Fin r, HasAll3Cycles G (binPred i) :=
    fun i => neg_replacement_gives_block_alt hb hr hkr hOrb f0 hf0 i o0 (wOf i) (hw_avoid i) (hw_neg i)
  have hbinPred_card : ∀ i : Fin r, subCard (binPred i) = b + 1 := by
    intro i
    have hfl : (allFin (b * r + r)).filter (binPred i) = (allFin (b * r + r)).filter (fun p => decide (binOf p = i)) :=
      List.filter_congr fun p _ => by
        cases h : binPred i p
        · symm; simp [← hbinPred_iff i p, h]
        · symm; exact decide_eq_true ((hbinPred_iff i p).mp h)
    unfold subCard; rw [hfl]; exact hbin_card i
  -- 3. Every 3-cycle in G MUST lie wholly inside a single bin!
  have h3_same_bin : ∀ a b' c : Fin (b * r + r),
      a ≠ b' → a ≠ c → b' ≠ c → G.mem (threeCycle a b' c) = true →
      binOf a = binOf b' ∧ binOf a = binOf c := by
    intro a b' c hab hac hbc hmem
    -- Helper: if ANY two elements x, y of {a, b', c} have binOf x ≠ binOf y, contradiction!
    have hno_cross : ∀ x y : Fin (b * r + r),
        (x = a ∨ x = b' ∨ x = c) → (y = a ∨ y = b' ∨ y = c) → binOf x ≠ binOf y → False := by
      intro x y hx hy hne_bin
      let T : Fin (b * r + r) → Bool := fun p => decide (p = a) || decide (p = b') || decide (p = c)
      have h3T : HasAll3Cycles G T := hasAll3Cycles_triple G hab hac hbc hmem
      have hcardT : subCard T ≥ 3 := by
        let L := [a, b', c]
        have hnd : L.Nodup := by simp [L, hab, hac, hbc]
        have hsub : ∀ p ∈ L, p ∈ (allFin (b * r + r)).filter T := by
          intro p hp; refine List.mem_filter.mpr ⟨mem_allFin p, ?_⟩
          simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl <;> simp [T]
        have hle := nodup_length_le_of_subset hnd hsub
        unfold subCard; simp only [L, List.length_cons, List.length_nil] at hle; omega
      have hxT : T x = true := by rcases hx with rfl | rfl | rfl <;> simp [T]
      have hyT : T y = true := by rcases hy with rfl | rfl | rfl <;> simp [T]
      let i₁ := binOf x
      let i₂ := binOf y
      have h3_1T : HasAll3Cycles G (fun p => binPred i₁ p || T p) :=
        three_cycles_merge_clean G (binPred i₁) T (h3_bin i₁) h3T
          (by rw [hbinPred_card i₁]; omega) hcardT x (hbinOf_spec x) hxT
      have hcard_1T : subCard (fun p => binPred i₁ p || T p) ≥ 3 := by
        have hsub : ∀ p ∈ (allFin (b * r + r)).filter (binPred i₁),
            p ∈ (allFin (b * r + r)).filter (fun p => binPred i₁ p || T p) := by
          intro p hp
          exact List.mem_filter.mpr ⟨mem_allFin p, by simp [(List.mem_filter.mp hp).2]⟩
        have hle := nodup_length_le_of_subset ((allFin_nodup _).filter _) hsub
        have hc := hbinPred_card i₁
        unfold subCard at hc ⊢; omega
      have h3_12 : HasAll3Cycles G (fun p => (binPred i₁ p || T p) || binPred i₂ p) :=
        three_cycles_merge_clean G (fun p => binPred i₁ p || T p) (binPred i₂) h3_1T (h3_bin i₂)
          hcard_1T (by rw [hbinPred_card i₂]; omega) y (by simp [hyT]) (hbinOf_spec y)
      exact block_swap_impossible_from_three_cycles hb hbeven hOrb f0 hf0 _ h3_12 hne_bin
        (fun t => by simp [i₁, binPred, mem_allFin])
        (fun t => by simp [i₂, binPred, mem_allFin])
    exact ⟨by by_contra h; exact hno_cross a b' (Or.inl rfl) (Or.inr (Or.inl rfl)) h,
           by by_contra h; exact hno_cross a c (Or.inl rfl) (Or.inr (Or.inr rfl)) h⟩
  -- 4. G preserves the bin partition!
  have hG_pres_bins : ∀ g : Perm (b * r + r), G.mem g = true →
      ∃ π : Perm r, ∀ p : Fin (b * r + r), binOf (g.toFun p) = π.toFun (binOf p) := by
    have hsame_bin_map : ∀ g : Perm (b * r + r), G.mem g = true →
        ∀ p q : Fin (b * r + r), binOf p = binOf q → binOf (g.toFun p) = binOf (g.toFun q) := by
      intro g hg p q hpq
      by_cases hpeq : p = q
      · rw [hpeq]
      · let i := binOf p
        obtain ⟨z1, z2, hz1, hz2, hz1p, hz2p, hz12⟩ := exists_two_other (binPred i)
          (by rw [hbinPred_card i]; omega) p
        have hex_z : ∃ z, binPred i z = true ∧ z ≠ p ∧ z ≠ q := by
          by_cases h1q : z1 = q
          · exact ⟨z2, hz2, hz2p, fun h => hz12 (h1q.trans h.symm)⟩
          · exact ⟨z1, hz1, hz1p, h1q⟩
        obtain ⟨z, hz, hzp, hzq⟩ := hex_z
        have h3pqz : G.mem (threeCycle p q z) = true :=
          h3_bin i p q z (hbinOf_spec p) ((hbinPred_iff i q).mpr hpq.symm) hz hpeq hzp.symm hzq.symm
        have hconj : G.mem (threeCycle (g.toFun p) (g.toFun q) (g.toFun z)) = true := by
          rw [← threeCycle_conj]
          exact G.comp_mem hg (G.comp_mem h3pqz (G.inv_mem hg))
        exact (h3_same_bin (g.toFun p) (g.toFun q) (g.toFun z)
          (fun h => hpeq (g.inj h)) (fun h => hzp.symm (g.inj h)) (fun h => hzq.symm (g.inj h)) hconj).1
    intro g hg
    let πf (i : Fin r) : Fin r := binOf (g.toFun (wOf i))
    let πinv (i : Fin r) : Fin r := binOf (g.invFun (wOf i))
    have hmap : ∀ p, binOf (g.toFun p) = πf (binOf p) := fun p =>
      hsame_bin_map g hg p (wOf (binOf p)) (hbinOf_wOf (binOf p)).symm
    have hmap_inv : ∀ p, binOf (g.invFun p) = πinv (binOf p) := fun p =>
      hsame_bin_map g.inv (G.inv_mem hg) p (wOf (binOf p)) (hbinOf_wOf (binOf p)).symm
    let π : Perm r :=
      { toFun := πf
        invFun := πinv
        left_inv := fun i => by
          change πinv (πf i) = i
          rw [← hbinOf_wOf i, ← hmap, ← hmap_inv, g.left_inv, hbinOf_wOf]
        right_inv := fun i => by
          change πf (πinv i) = i
          rw [← hbinOf_wOf i, ← hmap_inv, ← hmap, g.right_inv, hbinOf_wOf] }
    exact ⟨π, hmap⟩
  -- 5. Nonzero placements MUST respect the bin partition!
  have hzero_outside : ∀ f : Inj (b * r) (b * r + r), ¬ RespectsBins binOf f → F f = rzero := by
    intro f hno
    by_contra hne
    have hresp : RespectsBins binOf f := by
      rcases rlt_trichotomy rzero (F f) with hpos | heq | hneg
      · obtain ⟨g, hgG, hgf⟩ := hOrb.pos_transitive f0 f hf0 hpos
        obtain ⟨π, hπ⟩ := hG_pres_bins g hgG
        refine ⟨π, fun i t => ?_⟩
        have h1 := congrArg (fun q => q.toFun (slotIdx b r i t)) hgf
        simp only [leftCompPerm] at h1
        rw [← h1, hπ, hbinOf_f0]
      · exact False.elim (hne heq.symm)
      · let sw := Perm.swap (slotIdx b r i0 o0) (slotIdx b r i0 o1)
        let f' := f.compPerm sw
        have hf'_pos : rlt rzero (F f') := by
          rw [hOrb.intSwap_neg i0 o0 o1 f ho01]
          exact rlt_neg_zero_of_lt_zero hneg
        obtain ⟨g, hgG, hgf'⟩ := hOrb.pos_transitive f0 f' hf0 hf'_pos
        obtain ⟨π, hπ⟩ := hG_pres_bins g hgG
        refine ⟨π, fun i t => ?_⟩
        have hf'_bin : ∀ j s, binOf (f'.toFun (slotIdx b r j s)) = π.toFun j := by
          intro j s
          have h1 := congrArg (fun q => q.toFun (slotIdx b r j s)) hgf'
          simp only [leftCompPerm] at h1
          rw [← h1, hπ, hbinOf_f0]
        by_cases hi : i = i0
        · subst i
          by_cases ht0 : t = o0
          · subst t
            have h1 := hf'_bin i0 o1
            have hsw : sw.toFun (slotIdx b r i0 o1) = slotIdx b r i0 o0 := by
              simp [sw, Perm.swap]
            simp only [f', Inj.compPerm, hsw] at h1; exact h1
          · by_cases ht1 : t = o1
            · subst t
              have h1 := hf'_bin i0 o0
              have hsw : sw.toFun (slotIdx b r i0 o0) = slotIdx b r i0 o1 := by simp [sw, Perm.swap]
              simp only [f', Inj.compPerm, hsw] at h1; exact h1
            · have h1 := hf'_bin i0 t
              have hn0 : slotIdx b r i0 t ≠ slotIdx b r i0 o0 := fun h => ht0 (slotIdx_inj h).2
              have hn1 : slotIdx b r i0 t ≠ slotIdx b r i0 o1 := fun h => ht1 (slotIdx_inj h).2
              have hsw : sw.toFun (slotIdx b r i0 t) = slotIdx b r i0 t := by simp [sw, Perm.swap, hn0, hn1]
              simp only [f', Inj.compPerm, hsw] at h1; exact h1
        · have h1 := hf'_bin i t
          have hn0 : slotIdx b r i t ≠ slotIdx b r i0 o0 := fun h => hi (slotIdx_inj h).1
          have hn1 : slotIdx b r i t ≠ slotIdx b r i0 o1 := fun h => hi (slotIdx_inj h).1
          have hsw : sw.toFun (slotIdx b r i t) = slotIdx b r i t := by simp [sw, Perm.swap, hn0, hn1]
          simp only [f', Inj.compPerm, hsw] at h1; exact h1
    exact hno hresp
  -- 6. Build canonical bin-block permutation binBlockPerm π : Perm (b * r + r) for any π : Perm r!
  let binBlockFun (π : Perm r) (p : Fin (b * r + r)) : Fin (b * r + r) :=
    @dite _ (∃ s : Fin (b * r), f0.toFun s = p) (Classical.propDecidable _)
      (fun h => f0.toFun ((blockPerm hb1 π).toFun (Classical.choose h)))
      (fun _ => wOf (π.toFun (binOf p)))
  have hbb_f0 : ∀ (π : Perm r) (s : Fin (b * r)),
      binBlockFun π (f0.toFun s) = f0.toFun ((blockPerm hb1 π).toFun s) := by
    intro π s
    dsimp only [binBlockFun]
    split
    · next h =>
      have hs : Classical.choose h = s := f0.injective _ _ (Classical.choose_spec h)
      rw [hs]
    · next h => exact False.elim (h ⟨s, rfl⟩)
  have hbb_wOf : ∀ (π : Perm r) (i : Fin r), binBlockFun π (wOf i) = wOf (π.toFun i) := by
    intro π i
    dsimp only [binBlockFun]
    split
    · next h => exact False.elim (hw_avoid i (Classical.choose h) (Classical.choose_spec h))
    · rw [hbinOf_wOf]
  have hbb_inj : ∀ (π : Perm r) (p q : Fin (b * r + r)), binBlockFun π p = binBlockFun π q → p = q := by
    intro π p q hpq
    by_cases hp : ∃ s, f0.toFun s = p <;> by_cases hq : ∃ s, f0.toFun s = q
    · obtain ⟨s1, rfl⟩ := hp; obtain ⟨s2, rfl⟩ := hq
      rw [hbb_f0, hbb_f0] at hpq
      rw [(blockPerm hb1 π).inj (f0.injective _ _ hpq)]
    · obtain ⟨s1, rfl⟩ := hp
      obtain ⟨i2, rfl⟩ := hw_surj_spare q (fun s hs => hq ⟨s, hs⟩)
      rw [hbb_f0, hbb_wOf] at hpq
      exact False.elim (hw_avoid _ _ hpq)
    · obtain ⟨i1, rfl⟩ := hw_surj_spare p (fun s hs => hp ⟨s, hs⟩)
      obtain ⟨s2, rfl⟩ := hq
      rw [hbb_wOf, hbb_f0] at hpq
      exact False.elim (hw_avoid _ _ hpq.symm)
    · obtain ⟨i1, rfl⟩ := hw_surj_spare p (fun s hs => hp ⟨s, hs⟩)
      obtain ⟨i2, rfl⟩ := hw_surj_spare q (fun s hs => hq ⟨s, hs⟩)
      rw [hbb_wOf, hbb_wOf] at hpq
      rw [π.inj (hw_inj _ _ hpq)]
  let binBlockPerm (π : Perm r) : Perm (b * r + r) := Perm.ofInj (binBlockFun π) (hbb_inj π)
  have hbbP_f0 : ∀ π s, (binBlockPerm π).toFun (f0.toFun s) = f0.toFun ((blockPerm hb1 π).toFun s) := hbb_f0
  have hbbP_wOf : ∀ π i, (binBlockPerm π).toFun (wOf i) = wOf (π.toFun i) := hbb_wOf
  have hbbP_bin : ∀ π p, binOf ((binBlockPerm π).toFun p) = π.toFun (binOf p) := by
    intro π p
    by_cases hp : ∃ s, f0.toFun s = p
    · obtain ⟨s, rfl⟩ := hp
      have hs : s = slotIdx b r (slotBlock hb1 s) (slotOff hb1 s) := (slotIdx_block_off hb1 s).symm
      rw [hbbP_f0, hs]
      simp [blockPerm, slotBlock_slotIdx, slotOff_slotIdx, hbinOf_f0]
    · obtain ⟨i, rfl⟩ := hw_surj_spare p (fun s hs => hp ⟨s, hs⟩)
      rw [hbbP_wOf, hbinOf_wOf, hbinOf_wOf]
  have hbbP_id : binBlockPerm (Perm.id r) = Perm.id (b * r + r) := by
    apply Perm.ext; intro p
    by_cases hp : ∃ s, f0.toFun s = p
    · obtain ⟨s, rfl⟩ := hp; rw [hbbP_f0]; simp [blockPerm, Perm.id, slotIdx_block_off]
    · obtain ⟨i, rfl⟩ := hw_surj_spare p (fun s hs => hp ⟨s, hs⟩); rw [hbbP_wOf]; rfl
  have hbbP_comp : ∀ π₁ π₂ : Perm r, binBlockPerm (π₁.comp π₂) = (binBlockPerm π₁).comp (binBlockPerm π₂) := by
    intro π₁ π₂; apply Perm.ext; intro p
    by_cases hp : ∃ s, f0.toFun s = p
    · obtain ⟨s, rfl⟩ := hp
      simp only [Perm.comp, hbbP_f0]
      simp [blockPerm, slotBlock_slotIdx, slotOff_slotIdx]
    · obtain ⟨i, rfl⟩ := hw_surj_spare p (fun s hs => hp ⟨s, hs⟩)
      simp only [Perm.comp, hbbP_wOf]
  have hbbP_swap_sgn : ∀ {i₁ i₂ : Fin r}, i₁ ≠ i₂ → Perm.sgn (binBlockPerm (Perm.swap i₁ i₂)) = -1 := by
    intro i₁ i₂ hi12
    let ps : List (Fin (b * r + r) × Fin (b * r + r)) :=
      (wOf i₁, wOf i₂) :: (allFin b).map fun t => (f0.toFun (slotIdx b r i₁ t), f0.toFun (slotIdx b r i₂ t))
    have hps_ne : ∀ p ∈ ps, p.1 ≠ p.2 := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hm
      · exact fun h => hi12 (hw_inj _ _ h)
      · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hm
        exact fun h => hi12 (slotIdx_inj (f0.injective _ _ h)).1
    have hps_disj : ps.Pairwise fun p q => p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
      refine List.pairwise_cons.mpr ⟨?_, ?_⟩
      · intro q hq
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hq
        exact ⟨(hw_avoid i₁ _).symm, (hw_avoid i₁ _).symm, (hw_avoid i₂ _).symm, (hw_avoid i₂ _).symm⟩
      · rw [List.pairwise_map]
        exact (List.nodup_iff_pairwise_ne.mp (allFin_nodup b)).imp fun {t₁ t₂} hne =>
          ⟨fun h => hne (slotIdx_inj (f0.injective _ _ h)).2,
           fun h => hi12 (slotIdx_inj (f0.injective _ _ h)).1,
           fun h => hi12.symm (slotIdx_inj (f0.injective _ _ h)).1,
           fun h => hne (slotIdx_inj (f0.injective _ _ h)).2⟩
    have ⟨hsw, hfix⟩ := prodSwaps_apply ps hps_ne hps_disj
    have heq : binBlockPerm (Perm.swap i₁ i₂) = prodSwaps ps := by
      apply Perm.ext; intro p
      by_cases hp : ∃ s, f0.toFun s = p
      · obtain ⟨s, rfl⟩ := hp
        let j := slotBlock hb1 s; let t := slotOff hb1 s
        have hs : s = slotIdx b r j t := (slotIdx_block_off hb1 s).symm
        rw [hs, hbbP_f0]
        simp only [blockPerm, slotBlock_slotIdx, slotOff_slotIdx, Perm.swap]
        have hmem : (f0.toFun (slotIdx b r i₁ t), f0.toFun (slotIdx b r i₂ t)) ∈ ps :=
          List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t, mem_allFin t, rfl⟩)
        by_cases h1 : j = i₁
        · simp only [h1, ↓reduceIte]; exact (hsw _ hmem).1.symm
        · by_cases h2 : j = i₂
          · simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]; exact (hsw _ hmem).2.symm
          · simp only [h1, h2, ↓reduceIte]
            exact (hfix _ (fun q hq => by
              rcases List.mem_cons.mp hq with rfl | hm
              · exact ⟨hw_avoid i₁ _, hw_avoid i₂ _⟩
              · obtain ⟨t', _, rfl⟩ := List.mem_map.mp hm
                exact ⟨fun h => h1 (slotIdx_inj (f0.injective _ _ h)).1,
                       fun h => h2 (slotIdx_inj (f0.injective _ _ h)).1⟩)).symm
      · obtain ⟨j, rfl⟩ := hw_surj_spare p (fun s hs => hp ⟨s, hs⟩)
        rw [hbbP_wOf]; simp only [Perm.swap]
        have hmem0 : (wOf i₁, wOf i₂) ∈ ps := List.mem_cons_self ..
        by_cases h1 : j = i₁
        · simp only [h1, ↓reduceIte]; exact (hsw _ hmem0).1.symm
        · by_cases h2 : j = i₂
          · simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]; exact (hsw _ hmem0).2.symm
          · simp only [h1, h2, ↓reduceIte]
            exact (hfix _ (fun q hq => by
              rcases List.mem_cons.mp hq with rfl | hm
              · exact ⟨fun h => h1 (hw_inj _ _ h), fun h => h2 (hw_inj _ _ h)⟩
              · obtain ⟨t', _, rfl⟩ := List.mem_map.mp hm
                exact ⟨(hw_avoid j _).symm, (hw_avoid j _).symm⟩)).symm
    rw [heq, prodSwaps_sgn ps hps_ne]
    have hlen : ps.length = b + 1 := by simp [ps, allFin, List.length_finRange]
    have hodd : ps.length % 2 ≠ 0 := by omega
    simp [hodd]
  have hbbP_sgn : ∀ π : Perm r, Perm.sgn (binBlockPerm π) = Perm.sgn π := by
    apply perm_ind_swaps (fun π => Perm.sgn (binBlockPerm π) = Perm.sgn π)
    · rw [hbbP_id, Perm.sgn_id, Perm.sgn_id]
    · intro π a c hac ih
      rw [hbbP_comp, Perm.sgn_comp, Perm.sgn_comp, hbbP_swap_sgn hac, Perm.sgn_swap hac, ih]
  have hblockPerm_F : ∀ π : Perm r, ∀ f : Inj (b * r) (b * r + r),
      F (f.compPerm (blockPerm hb1 π)) = rmul (rInt (Perm.sgn π)) (F f) := by
    intro π
    apply perm_ind_swaps (fun π => ∀ f, F (f.compPerm (blockPerm hb1 π)) = rmul (rInt (Perm.sgn π)) (F f))
    · intro f
      have hid : blockPerm hb1 (Perm.id r) = Perm.id (b * r) := by
        apply Perm.ext; intro s; simp [blockPerm, Perm.id, slotIdx_block_off]
      rw [hid, Inj.compPerm_id, Perm.sgn_id, rInt_one, rone_mul]
    · intro σ a c hac ih f
      have hcomp : blockPerm hb1 ((Perm.swap a c).comp σ) = (blockSwap hb1 a c).comp (blockPerm hb1 σ) := by
        apply Perm.ext; intro s
        simp only [blockPerm, blockSwap, Perm.comp, Perm.swap, slotBlock_slotIdx, slotOff_slotIdx]
        by_cases h1 : σ.toFun (slotBlock hb1 s) = a
        · simp [h1]
        · simp only [h1, ↓reduceIte]
          by_cases h2 : σ.toFun (slotBlock hb1 s) = c <;> simp [h2]
      rw [hcomp, ← Inj.compPerm_assoc, ih, hOrb.blkSwap_neg a c _ hac, Perm.sgn_comp, Perm.sgn_swap hac]
      rw [rInt_sign_mul (-1) (Perm.sgn σ) (Or.inr rfl) (Perm.sgn_pm1 σ), rInt_neg_one, rneg_one_mul, rneg_mul, rmul_neg]
  -- 7. For ANY bin-preserving permutation g : Perm (b * r + r), F (leftCompPerm g f0) = sgn(g) · F f0!
  have hbin_perm_F : ∀ (g : Perm (b * r + r)) (π : Perm r),
      (∀ p, binOf (g.toFun p) = π.toFun (binOf p)) →
      F (leftCompPerm g f0) = rmul (rInt (Perm.sgn g)) (F f0) := by
    intro g π hπ
    -- Decompose g = h ∘ (binBlockPerm π), where h fixes EVERY bin!
    let h := g.comp (binBlockPerm π).inv
    have hg_eq : g = h.comp (binBlockPerm π) := by
      apply Perm.ext; intro p; simp [h, Perm.comp, Perm.inv, (binBlockPerm π).left_inv]
    have hh_fix : ∀ p, binOf (h.toFun p) = binOf p := by
      intro p
      have h1 := hbbP_bin π ((binBlockPerm π).invFun p)
      rw [(binBlockPerm π).right_inv] at h1
      simp only [h, Perm.comp, Perm.inv, hπ]
      exact h1.symm
    -- Restrict h to each bin i : Fin r
    let hBin (i : Fin r) : Perm (b * r + r) :=
      { toFun := fun p => if binOf p = i then h.toFun p else p
        invFun := fun p => if binOf p = i then h.invFun p else p
        left_inv := fun p => by
          by_cases hp : binOf p = i
          · simp only [hp, ↓reduceIte, hh_fix p, h.left_inv]
          · simp [hp]
        right_inv := fun p => by
          by_cases hp : binOf p = i
          · have hhi : binOf (h.invFun p) = i := by rw [← hh_fix (h.invFun p), h.right_inv]; exact hp
            simp only [hp, hhi, ↓reduceIte, h.right_inv]
          · simp [hp] }
    let swBin (i : Fin r) : Perm (b * r + r) :=
      Perm.swap (f0.toFun (slotIdx b r i o0)) (f0.toFun (slotIdx b r i o1))
    have hsw_ne : ∀ i : Fin r, f0.toFun (slotIdx b r i o0) ≠ f0.toFun (slotIdx b r i o1) :=
      fun i h => ho01 (slotIdx_inj (f0.injective _ _ h)).2
    let mask (i : Fin r) : Bool := decide (Perm.sgn (hBin i) = -1)
    let hEvenBin (i : Fin r) : Perm (b * r + r) := if mask i then (hBin i).comp (swBin i) else hBin i
    let hFlipBin (i : Fin r) : Perm (b * r + r) := if mask i then swBin i else Perm.id (b * r + r)
    -- Each hEvenBin i is supported on bin i and has sgn = +1, so hEvenBin i ∈ G!
    have hhEven_G : ∀ i : Fin r, G.mem (hEvenBin i) = true := by
      intro i
      apply perm_even_in_G_of_hasAll3Cycles G (binPred i) (h3_bin i) (hEvenBin i)
      · intro p hp
        have hbp : binOf p ≠ i := fun h => by
          have := (hbinPred_iff i p).mpr h; rw [hp] at this; cases this
        have hn0 : p ≠ f0.toFun (slotIdx b r i o0) := fun h => hbp (h ▸ hbinOf_f0 i o0)
        have hn1 : p ≠ f0.toFun (slotIdx b r i o1) := fun h => hbp (h ▸ hbinOf_f0 i o1)
        dsimp only [hEvenBin]
        cases mask i
        · simp [hBin, hbp]
        · simp [Perm.comp, swBin, Perm.swap, hn0, hn1, hBin, hbp]
      · dsimp only [hEvenBin]
        cases hm : mask i
        · rcases Perm.sgn_pm1 (hBin i) with h1 | h1
          · exact h1
          · exfalso; have : mask i = true := decide_eq_true h1; rw [hm] at this; cases this
        · have h1 : Perm.sgn (hBin i) = -1 := of_decide_eq_true hm
          simp only [↓reduceIte]
          rw [Perm.sgn_comp, h1, Perm.sgn_swap (hsw_ne i)]; rfl
    -- Fold composition over a Nodup list of bins
    let foldBins (fn : Fin r → Perm (b * r + r)) (L : List (Fin r)) : Perm (b * r + r) :=
      L.foldr (fun i acc => (fn i).comp acc) (Perm.id (b * r + r))
    have hfold_apply : ∀ (fn : Fin r → Perm (b * r + r)),
        (∀ i p, binOf p ≠ i → (fn i).toFun p = p) →
        (∀ i p, binOf ((fn i).toFun p) = binOf p) →
        ∀ (L : List (Fin r)), L.Nodup → ∀ p : Fin (b * r + r),
          (foldBins fn L).toFun p = if binOf p ∈ L then (fn (binOf p)).toFun p else p := by
      intro fn hfix hpres L
      induction L with
      | nil => intro _ p; rfl
      | cons i tl ih =>
        intro hnd p
        have ⟨hi_tl, htl_nd⟩ := List.nodup_cons.mp hnd
        change (fn i).toFun ((foldBins fn tl).toFun p) = _
        rw [ih htl_nd p]
        by_cases hbi : binOf p = i
        · simp only [hbi, hi_tl, ↓reduceIte, List.mem_cons, true_or]
        · by_cases htl : binOf p ∈ tl
          · simp only [htl, ↓reduceIte, List.mem_cons, hbi, false_or]
            rw [hfix i _ (by rw [hpres]; exact hbi)]
          · simp only [htl, ↓reduceIte, List.mem_cons, hbi, false_or]
            exact hfix i p hbi
    let hEven := foldBins hEvenBin (allFin r)
    let hFlip := foldBins hFlipBin (allFin r)
    have hhEven_in_G : G.mem hEven = true := by
      have hgen : ∀ L : List (Fin r), G.mem (foldBins hEvenBin L) = true := by
        intro L; induction L with
        | nil => exact G.id_mem
        | cons i tl ih => exact G.comp_mem (hhEven_G i) ih
      exact hgen (allFin r)
    have hhEven_sgn : Perm.sgn hEven = 1 := by
      have hgen : ∀ L : List (Fin r), Perm.sgn (foldBins hEvenBin L) = 1 := by
        intro L; induction L with
        | nil => exact Perm.sgn_id _
        | cons i tl ih =>
          change Perm.sgn ((hEvenBin i).comp (foldBins hEvenBin tl)) = 1
          rw [Perm.sgn_comp, ih]
          have h1 : Perm.sgn (hEvenBin i) = 1 := by
            dsimp only [hEvenBin]
            cases hm : mask i
            · rcases Perm.sgn_pm1 (hBin i) with h1 | h1
              · exact h1
              · exfalso; have : mask i = true := decide_eq_true h1; rw [hm] at this; cases this
            · simp only [↓reduceIte]
              rw [Perm.sgn_comp, of_decide_eq_true hm, Perm.sgn_swap (hsw_ne i)]; rfl
          rw [h1]; rfl
      exact hgen (allFin r)
    have hhFlip_sgn : Perm.sgn hFlip = if evenParity mask then 1 else -1 := by
      have hgen : ∀ L : List (Fin r), Perm.sgn (foldBins hFlipBin L) = if (L.filter mask).length % 2 = 0 then 1 else -1 := by
        intro L; induction L with
        | nil => exact Perm.sgn_id _
        | cons i tl ih =>
          change Perm.sgn ((hFlipBin i).comp (foldBins hFlipBin tl)) = _
          rw [Perm.sgn_comp, ih, List.filter_cons]
          dsimp only [hFlipBin]
          cases hm : mask i
          · simp [Perm.sgn_id]
          · simp only [↓reduceIte, swBin, Perm.sgn_swap (hsw_ne i), List.length_cons]
            by_cases h1 : (tl.filter mask).length % 2 = 0
            · have h2 : ((tl.filter mask).length + 1) % 2 ≠ 0 := by omega
              simp [h1, h2]
            · have h2 : ((tl.filter mask).length + 1) % 2 = 0 := by omega
              simp [h1, h2]
      have := hgen (allFin r)
      simp only [evenParity, beq_iff_eq]; exact this
    -- Check h = hEven ∘ hFlip pointwise!
    have hsw_pres : ∀ i p, binOf ((swBin i).toFun p) = binOf p := by
      intro i p; simp only [swBin, Perm.swap]
      by_cases h1 : p = f0.toFun (slotIdx b r i o0)
      · subst p; simp [hbinOf_f0]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : p = f0.toFun (slotIdx b r i o1)
        · subst p; simp [hbinOf_f0]
        · simp [h2]
    have hsw_fix : ∀ i p, binOf p ≠ i → (swBin i).toFun p = p := by
      intro i p hne
      have h1 : p ≠ f0.toFun (slotIdx b r i o0) := fun h => hne (h ▸ hbinOf_f0 i o0)
      have h2 : p ≠ f0.toFun (slotIdx b r i o1) := fun h => hne (h ▸ hbinOf_f0 i o1)
      simp [swBin, Perm.swap, h1, h2]
    have hhFlip_apply : ∀ p, hFlip.toFun p = (hFlipBin (binOf p)).toFun p := by
      intro p
      have := hfold_apply hFlipBin
        (fun i q hne => by dsimp only [hFlipBin]; cases mask i; rfl; exact hsw_fix i q hne)
        (fun i q => by dsimp only [hFlipBin]; cases mask i; rfl; exact hsw_pres i q)
        (allFin r) (allFin_nodup r) p
      simpa [mem_allFin] using this
    have hhEven_apply : ∀ p, hEven.toFun p = (hEvenBin (binOf p)).toFun p := by
      intro p
      have := hfold_apply hEvenBin
        (fun i q hne => by
          dsimp only [hEvenBin]; cases mask i
          · simp [hBin, hne]
          · simp [Perm.comp, hsw_fix i q hne, hBin, hne])
        (fun i q => by
          dsimp only [hEvenBin]; cases mask i
          · simp only [hBin]; by_cases hq : binOf q = i <;> simp [hq, hh_fix]
          · simp only [Perm.comp, hBin]
            have hq' := hsw_pres i q
            by_cases hq : binOf q = i <;> simp [hq', hq, hh_fix])
        (allFin r) (allFin_nodup r) p
      simpa [mem_allFin] using this
    have hh_eq : h = hEven.comp hFlip := by
      apply Perm.ext; intro p
      simp only [Perm.comp, hhFlip_apply]
      have hb_fl : binOf ((hFlipBin (binOf p)).toFun p) = binOf p := by
        dsimp only [hFlipBin]; cases mask (binOf p); rfl; exact hsw_pres _ p
      rw [hhEven_apply, hb_fl]
      dsimp only [hEvenBin, hFlipBin]
      cases mask (binOf p)
      · simp [hBin, Perm.id]
      · simp only [Perm.comp, hBin, hsw_pres, ↓reduceIte]
        have hsq : (swBin (binOf p)).toFun ((swBin (binOf p)).toFun p) = p := (swBin (binOf p)).left_inv p
        rw [hsq]
    -- Compute leftCompPerm hFlip (f0.compPerm (blockPerm hb1 π))!
    have hflip_act : leftCompPerm hFlip (f0.compPerm (blockPerm hb1 π)) =
        (f0.compPerm (blockPerm hb1 π)).compPerm (flipMaskPerm hb1 o0 o1 (fun i => mask (π.toFun i))) := by
      apply Inj.ext; intro s
      let j := slotBlock hb1 s; let t := slotOff hb1 s
      have hs : s = slotIdx b r j t := (slotIdx_block_off hb1 s).symm
      rw [hs]
      simp only [leftCompPerm, Inj.compPerm, blockPerm, slotBlock_slotIdx, slotOff_slotIdx, hhFlip_apply, hbinOf_f0]
      simp only [hFlipBin, flipMaskPerm, slotBlock_slotIdx, slotOff_slotIdx]
      cases hm : mask (π.toFun j)
      · simp [Perm.id, slotBlock_slotIdx, slotOff_slotIdx]
      · simp only [↓reduceIte, swBin, Perm.swap]
        by_cases ht0 : t = o0
        · simp [ht0, slotBlock_slotIdx, slotOff_slotIdx]
        · simp only [ht0, ↓reduceIte]
          have hn0 : f0.toFun (slotIdx b r (π.toFun j) t) ≠ f0.toFun (slotIdx b r (π.toFun j) o0) :=
            fun h => ht0 (slotIdx_inj (f0.injective _ _ h)).2
          simp only [hn0, ↓reduceIte]
          by_cases ht1 : t = o1
          · simp [ht1, slotBlock_slotIdx, slotOff_slotIdx]
          · have hn1 : f0.toFun (slotIdx b r (π.toFun j) t) ≠ f0.toFun (slotIdx b r (π.toFun j) o1) :=
              fun h => ht1 (slotIdx_inj (f0.injective _ _ h)).2
            simp [ht1, hn1, slotBlock_slotIdx, slotOff_slotIdx]
    have hbb_act : leftCompPerm (binBlockPerm π) f0 = f0.compPerm (blockPerm hb1 π) :=
      Inj.ext fun s => hbbP_f0 π s
    -- Combine everything!
    calc F (leftCompPerm g f0)
        = F (leftCompPerm hEven (leftCompPerm hFlip (leftCompPerm (binBlockPerm π) f0))) := by
            rw [hg_eq, hh_eq, leftCompPerm_comp, leftCompPerm_comp]
      _ = F (leftCompPerm hFlip (f0.compPerm (blockPerm hb1 π))) := by
            rw [hOrb.G_preserves hEven hhEven_in_G, hbb_act]
      _ = F ((f0.compPerm (blockPerm hb1 π)).compPerm (flipMaskPerm hb1 o0 o1 (fun i => mask (π.toFun i)))) := by
            rw [hflip_act]
      _ = (if evenParity (fun i => mask (π.toFun i)) then F (f0.compPerm (blockPerm hb1 π))
           else rneg (F (f0.compPerm (blockPerm hb1 π)))) :=
            flipMaskPerm_preserves_F hb1 hOrb ho01 _ _
      _ = rmul (rInt (Perm.sgn hFlip)) (F (f0.compPerm (blockPerm hb1 π))) := by
            rw [evenParity_comp_perm, hhFlip_sgn]
            cases evenParity mask
            · simp [rInt_neg_one, rneg_one_mul]
            · simp [rInt_one, rone_mul]
      _ = rmul (rInt (Perm.sgn hFlip)) (rmul (rInt (Perm.sgn π)) (F f0)) := by
            rw [hblockPerm_F π f0]
      _ = rmul (rInt (Perm.sgn g)) (F f0) := by
            rw [← rmul_assoc, ← rInt_sign_mul _ _ (Perm.sgn_pm1 hFlip) (Perm.sgn_pm1 π)]
            have hsgn_g : Perm.sgn g = Perm.sgn hFlip * Perm.sgn π := by
              rw [hg_eq, hh_eq, Perm.sgn_comp, Perm.sgn_comp, hhEven_sgn, hbbP_sgn, Int.one_mul]
            rw [hsgn_g]
  -- 8. Existence & uniqueness of bin-preserving extension g for every RespectsBins binOf f!
  have hext : ∀ f : Inj (b * r) (b * r + r), RespectsBins binOf f →
      ∃ g : Perm (b * r + r),
        (∃ π : Perm r, ∀ p, binOf (g.toFun p) = π.toFun (binOf p)) ∧
        leftCompPerm g f0 = f ∧
        F f = rmul (rInt (Perm.sgn g)) (F f0) ∧
        (∀ g' : Perm (b * r + r),
          (∃ π' : Perm r, ∀ p, binOf (g'.toFun p) = π'.toFun (binOf p)) →
          leftCompPerm g' f0 = f → g' = g) := by
    intro f ⟨π, hπf⟩
    -- For each block i : Fin r, find the UNIQUE unused position wf(i) in bin (π i)!
    have hex_wf : ∀ i : Fin r, ∃ u : Fin (b * r + r),
        binOf u = π.toFun i ∧ (∀ t : Fin b, f.toFun (slotIdx b r i t) ≠ u) ∧
        (∀ v : Fin (b * r + r), binOf v = π.toFun i → (∀ t : Fin b, f.toFun (slotIdx b r i t) ≠ v) → v = u) := by
      intro i
      let binI := (allFin (b * r + r)).filter fun p => decide (binOf p = π.toFun i)
      let inImg (p : Fin (b * r + r)) : Bool := (allFin b).any fun t => decide (f.toFun (slotIdx b r i t) = p)
      have hbinI_len : binI.length = b + 1 := hbin_card (π.toFun i)
      have hmatch_len : (binI.filter inImg).length = b := by
        let L1 := (allFin b).map fun t => f.toFun (slotIdx b r i t)
        let L2 := binI.filter inImg
        have hnd1 : L1.Nodup := nodup_map_on (allFin_nodup b) (fun _ _ _ _ h => (slotIdx_inj (f.injective _ _ h)).2)
        have hsame : ∀ p, p ∈ L1 ↔ p ∈ L2 := by
          intro p
          simp only [L1, L2, binI, inImg, List.mem_map, mem_allFin, true_and, List.mem_filter,
            decide_eq_true_eq, List.any_eq_true]
          constructor
          · rintro ⟨t, rfl⟩; exact ⟨hπf i t, ⟨t, rfl⟩⟩
          · rintro ⟨_, ⟨t, rfl⟩⟩; exact ⟨t, rfl⟩
        have ha := nodup_length_le_of_subset hnd1 (fun p hp => (hsame p).mp hp)
        have hb' := nodup_length_le_of_subset (((allFin_nodup _).filter _).filter _) (fun p hp => (hsame p).mpr hp)
        simp only [L1, L2, binI, List.length_map, allFin, List.length_finRange] at ha hb' ⊢; omega
      let rem := binI.filter fun p => !inImg p
      have hrem_len : rem.length = 1 := by
        have h1 := length_filter_add_not inImg binI
        simp only [rem] at ⊢; omega
      cases hrem_eq : rem with
      | nil => simp [hrem_eq] at hrem_len
      | cons u tl =>
        cases tl with
        | cons u2 tl2 => simp [hrem_eq] at hrem_len
        | nil =>
          have hu_mem : u ∈ rem := by rw [hrem_eq]; exact List.mem_cons_self ..
          have hu_bin : binOf u = π.toFun i := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hu_mem).1).2
          have hu_not : ∀ t : Fin b, f.toFun (slotIdx b r i t) ≠ u := by
            intro t ht
            have h1 := (List.mem_filter.mp hu_mem).2
            have h2 : inImg u = true := by simp [inImg, mem_allFin]; exact ⟨t, ht⟩
            simp [h2] at h1
          refine ⟨u, hu_bin, hu_not, fun v hv_bin hv_not => ?_⟩
          have hv_mem : v ∈ rem := by
            refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem_allFin v, decide_eq_true hv_bin⟩, ?_⟩
            simp only [Bool.not_eq_true', inImg, List.any_eq_false]
            intro t _; simp [hv_not t]
          rw [hrem_eq] at hv_mem
          rcases List.mem_cons.mp hv_mem with rfl | hnil
          · rfl
          · cases hnil
    let wf (i : Fin r) : Fin (b * r + r) := Classical.choose (hex_wf i)
    have hwf_bin : ∀ i, binOf (wf i) = π.toFun i := fun i => (Classical.choose_spec (hex_wf i)).1
    have hwf_not : ∀ i t, f.toFun (slotIdx b r i t) ≠ wf i := fun i => (Classical.choose_spec (hex_wf i)).2.1
    have hwf_uniq : ∀ i v, binOf v = π.toFun i → (∀ t, f.toFun (slotIdx b r i t) ≠ v) → v = wf i :=
      fun i => (Classical.choose_spec (hex_wf i)).2.2
    let gFun (p : Fin (b * r + r)) : Fin (b * r + r) :=
      @dite _ (∃ s : Fin (b * r), f0.toFun s = p) (Classical.propDecidable _)
        (fun h => f.toFun (Classical.choose h))
        (fun _ => wf (binOf p))
    have hgFun_f0 : ∀ s, gFun (f0.toFun s) = f.toFun s := by
      intro s; dsimp only [gFun]; split
      · next h => rw [f0.injective _ _ (Classical.choose_spec h)]
      · next h => exact False.elim (h ⟨s, rfl⟩)
    have hgFun_wOf : ∀ i, gFun (wOf i) = wf i := by
      intro i; dsimp only [gFun]; split
      · next h => exact False.elim (hw_avoid i (Classical.choose h) (Classical.choose_spec h))
      · rw [hbinOf_wOf]
    have hgFun_inj : ∀ p q, gFun p = gFun q → p = q := by
      intro p q hpq
      by_cases hp : ∃ s, f0.toFun s = p <;> by_cases hq : ∃ s, f0.toFun s = q
      · obtain ⟨s1, rfl⟩ := hp; obtain ⟨s2, rfl⟩ := hq
        rw [hgFun_f0, hgFun_f0] at hpq; rw [f.injective _ _ hpq]
      · obtain ⟨s1, rfl⟩ := hp; obtain ⟨i2, rfl⟩ := hw_surj_spare q (fun s hs => hq ⟨s, hs⟩)
        rw [hgFun_f0, hgFun_wOf] at hpq
        have hs1 : s1 = slotIdx b r (slotBlock hb1 s1) (slotOff hb1 s1) := (slotIdx_block_off hb1 s1).symm
        rw [hs1] at hpq
        have hbi : slotBlock hb1 s1 = i2 := π.inj (by rw [← hπf (slotBlock hb1 s1) (slotOff hb1 s1), hpq, hwf_bin])
        rw [hbi] at hpq
        exact False.elim (hwf_not i2 (slotOff hb1 s1) hpq)
      · obtain ⟨i1, rfl⟩ := hw_surj_spare p (fun s hs => hp ⟨s, hs⟩); obtain ⟨s2, rfl⟩ := hq
        rw [hgFun_wOf, hgFun_f0] at hpq
        have hs2 : s2 = slotIdx b r (slotBlock hb1 s2) (slotOff hb1 s2) := (slotIdx_block_off hb1 s2).symm
        rw [hs2] at hpq
        have hbi : slotBlock hb1 s2 = i1 := π.inj (by rw [← hπf (slotBlock hb1 s2) (slotOff hb1 s2), ← hpq, hwf_bin])
        rw [hbi] at hpq
        exact False.elim (hwf_not i1 (slotOff hb1 s2) hpq.symm)
      · obtain ⟨i1, rfl⟩ := hw_surj_spare p (fun s hs => hp ⟨s, hs⟩)
        obtain ⟨i2, rfl⟩ := hw_surj_spare q (fun s hs => hq ⟨s, hs⟩)
        rw [hgFun_wOf, hgFun_wOf] at hpq
        have hi : i1 = i2 := π.inj (by rw [← hwf_bin i1, hpq, hwf_bin i2])
        rw [hi]
    let g : Perm (b * r + r) := Perm.ofInj gFun hgFun_inj
    have hg_act : leftCompPerm g f0 = f := Inj.ext hgFun_f0
    have hg_bin : ∀ p, binOf (g.toFun p) = π.toFun (binOf p) := by
      intro p
      by_cases hp : ∃ s, f0.toFun s = p
      · obtain ⟨s, rfl⟩ := hp
        have hs : s = slotIdx b r (slotBlock hb1 s) (slotOff hb1 s) := (slotIdx_block_off hb1 s).symm
        rw [hs]; change binOf (gFun (f0.toFun (slotIdx b r (slotBlock hb1 s) (slotOff hb1 s)))) = _
        rw [hgFun_f0, hπf, hbinOf_f0]
      · obtain ⟨i, rfl⟩ := hw_surj_spare p (fun s hs => hp ⟨s, hs⟩)
        change binOf (gFun (wOf i)) = _; rw [hgFun_wOf, hwf_bin, hbinOf_wOf]
    have hg_F : F f = rmul (rInt (Perm.sgn g)) (F f0) := by
      rw [← hg_act]; exact hbin_perm_F g π hg_bin
    refine ⟨g, ⟨π, hg_bin⟩, hg_act, hg_F, fun g' ⟨π', hπ'⟩ hg'f => ?_⟩
    have hπeq : ∀ i, π'.toFun i = π.toFun i := by
      intro i
      have h1 := congrArg (fun q => q.toFun (slotIdx b r i o0)) hg'f
      simp only [leftCompPerm] at h1
      rw [← hπf i o0, ← h1, hπ', hbinOf_f0]
    apply Perm.ext; intro p
    by_cases hp : ∃ s, f0.toFun s = p
    · obtain ⟨s, rfl⟩ := hp
      have h1 := congrArg (fun q => q.toFun s) hg'f
      have h2 := congrArg (fun q => q.toFun s) hg_act
      exact h1.trans h2.symm
    · obtain ⟨i, rfl⟩ := hw_surj_spare p (fun s hs => hp ⟨s, hs⟩)
      change g'.toFun (wOf i) = gFun (wOf i)
      rw [hgFun_wOf]
      refine hwf_uniq i (g'.toFun (wOf i)) (by rw [hπ', hbinOf_wOf, hπeq]) (fun t ht => ?_)
      have h1 := congrArg (fun q => q.toFun (slotIdx b r i t)) hg'f
      simp only [leftCompPerm] at h1
      exact hw_avoid i (slotIdx b r i t) (g'.inj (h1.trans ht))
  -- 9. Exact nonzero characterization: F f ≠ 0 ↔ RespectsBins binOf f!
  have hsupp_iff : ∀ f : Inj (b * r) (b * r + r), F f ≠ rzero ↔ RespectsBins binOf f := by
    intro f
    constructor
    · intro hne; by_contra hno; exact hne (hzero_outside f hno)
    · intro hresp
      obtain ⟨g, _, _, hFg, _⟩ := hext f hresp
      rw [hFg]
      rcases Perm.sgn_pm1 g with h1 | h1
      · rw [h1, rInt_one, rone_mul]; exact (rne_of_lt hf0).symm
      · rw [h1, rInt_neg_one, rneg_one_mul]
        intro hneg0
        have h0 : F f0 = rzero := by rw [← rneg_neg (F f0), hneg0, rneg_zero]
        exact (rne_of_lt hf0).symm h0
  exact ⟨binOf, hbin_card, hbinOf_f0, hG_pres_bins, hzero_outside, hext, hsupp_iff⟩

-- ============================================================================
-- Section 10: Concrete Int Specializations & Pure-Kernel Axiom Audit
-- ============================================================================

/-- Concrete `Int` instantiation of `even_width_orbit_k_ge_r` (`Blocks.md` §3, `k ≥ r`). -/
theorem even_width_orbit_k_ge_r_Int {b r k : Nat}
    (hb : b ≥ 2) (hbeven : b % 2 = 0) (hr : r ≥ 3)
    (F : Inj (b * r) (b * r + k) → Int) (G : SlotGroup (b * r + k))
    (hOrb : EvenBlockOrbit (by omega : b ≥ 1) F G)
    (hpos : ∃ f0, (0 : Int) < F f0) :
    k ≥ r :=
  even_width_orbit_k_ge_r hb hbeven hr F G hOrb hpos

/-- Concrete `Int` instantiation of `even_width_orbit_exact_rigidity` (`Blocks.md` §3 Step 4, `k = r`). -/
theorem even_width_orbit_exact_rigidity_Int {b r : Nat}
    (hb : b ≥ 2) (hbeven : b % 2 = 0) (hr : r ≥ 3)
    (F : Inj (b * r) (b * r + r) → Int) (G : SlotGroup (b * r + r))
    (hOrb : EvenBlockOrbit (by omega : b ≥ 1) F G)
    (f0 : Inj (b * r) (b * r + r)) (hf0 : (0 : Int) < F f0) :
    ∃ binOf : Fin (b * r + r) → Fin r,
      (∀ i : Fin r, subCard (fun p => decide (binOf p = i)) = b + 1) ∧
      (∀ (i : Fin r) (t : Fin b), binOf (f0.toFun (slotIdx b r i t)) = i) ∧
      (∀ g : Perm (b * r + r), G.mem g = true →
        ∃ π : Perm r, ∀ p : Fin (b * r + r), binOf (g.toFun p) = π.toFun (binOf p)) ∧
      (∀ f : Inj (b * r) (b * r + r), ¬ RespectsBins binOf f → F f = 0) ∧
      (∀ f : Inj (b * r) (b * r + r), RespectsBins binOf f →
        ∃ g : Perm (b * r + r),
          (∃ π : Perm r, ∀ p, binOf (g.toFun p) = π.toFun (binOf p)) ∧
          leftCompPerm g f0 = f ∧
          F f = Perm.sgn g * F f0 ∧
          (∀ g' : Perm (b * r + r),
            (∃ π' : Perm r, ∀ p, binOf (g'.toFun p) = π'.toFun (binOf p)) →
            leftCompPerm g' f0 = f → g' = g)) ∧
      (∀ f : Inj (b * r) (b * r + r), F f ≠ 0 ↔ RespectsBins binOf f) := by
  obtain ⟨binOf, hcard, hf0b, hG, hzero, hext, hsupp⟩ :=
    even_width_orbit_exact_rigidity hb hbeven hr F G hOrb f0 hf0
  refine ⟨binOf, hcard, hf0b, hG, hzero, fun f hresp => ?_, hsupp⟩
  obtain ⟨g, hπ, hact, hFg, huniq⟩ := hext f hresp
  refine ⟨g, hπ, hact, ?_, huniq⟩
  rcases Perm.sgn_pm1 g with h1 | h1
  · rw [h1] at hFg ⊢; exact hFg
  · rw [h1] at hFg ⊢; exact hFg

#print axioms no_C2_quotient_of_Sk
#print axioms even_width_orbit_k_ge_r
#print axioms even_width_orbit_exact_rigidity
#print axioms even_width_orbit_k_ge_r_Int
#print axioms even_width_orbit_exact_rigidity_Int

end M1Orbit
