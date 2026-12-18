/-!
Complete, pure-kernel Lean 4.36.0 formalization (zero Mathlib, zero sorry) of
Proposition 1 of `output/2026-12-16_gnomon-lts-pendant/Ordinary.md`:

  **Theorem (Isolated Ordinary Mark Edge Reconstruction).**
  Let `C` be a finite connected simple graph of minimum degree at least 2, and
  let `G` be obtained from `C` by attaching a single leaf `x` to a vertex `v`
  of core degree `r ≥ 3` whose neighbors in `C` all have core degree `2`
  (no independence assumption on bivalent vertices and no degree-gap assumption
  are required). Then any simple graph `H` with the same unlabeled spanning
  edge deck as `G` is isomorphic to `G`.

Everything is proved directly from the exact definition of finite simple graphs
on `Fin n` and exact unlabeled spanning edge-deck equality (`EdgeDeckEq G H`):
  - Kelly binomial-star degree histogram recovery from `EdgeDeckEq`,
  - Isolate-card core recovery and mark-degree recovery via `∑ deg(u)^2`,
  - Special-card counting proving every mark neighbor is bivalent in both rivals,
  - Edge-deck pullback to opposite repairs on labeled states,
  - Simple-path alternating mark-transfer induction proving `C` is bipartite
    between `{deg ∈ {r, r+1}}` and `{deg = 2}`,
  - Three forced exchanges at an unmarked degree-`r` ordinary vertex returning
    to the exact original labeled graph `G` after 3 parity flips (`r = 3` and
    `r ≥ 4` both handled completely).
-/

namespace OrdinaryIsolatedMark

/-! ### Section 1: Finite sums, counts, and binomial coefficients on `Fin n` -/

def finSum : ∀ {n : Nat}, (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f ⟨i.val, by omega⟩) + f ⟨n, Nat.lt_succ_self n⟩

def finCount {n : Nat} (p : Fin n → Bool) : Nat :=
  finSum (fun i => if p i then 1 else 0)

theorem finSum_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h ⟨i.val, by omega⟩), h ⟨n, Nat.lt_succ_self n⟩]

theorem finCount_congr {n : Nat} {p q : Fin n → Bool} (h : ∀ i, p i = q i) :
    finCount p = finCount q :=
  finSum_congr (fun i => by rw [h i])

theorem finSum_add {n : Nat} (f g : Fin n → Nat) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f ⟨i.val, by omega⟩) (fun i => g ⟨i.val, by omega⟩)]
    omega

theorem finSum_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f ⟨i.val, by omega⟩), Nat.mul_add]

theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih]

theorem finSum_eq_zero_iff {n : Nat} (f : Fin n → Nat) :
    finSum f = 0 ↔ ∀ i, f i = 0 := by
  induction n with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; rfl
  | succ n ih =>
    simp only [finSum]
    constructor
    · intro h i
      have h1 : finSum (fun j : Fin n => f ⟨j.val, by omega⟩) = 0 := by omega
      have h2 : f ⟨n, Nat.lt_succ_self n⟩ = 0 := by omega
      by_cases hi : i.val < n
      · exact (ih _).mp h1 ⟨i.val, hi⟩
      · have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
        rw [heq]; exact h2
    · intro h
      have h1 := (ih (fun j : Fin n => f ⟨j.val, by omega⟩)).mpr (fun j => h ⟨j.val, by omega⟩)
      have h2 := h ⟨n, Nat.lt_succ_self n⟩
      omega

theorem finCount_eq_zero_iff {n : Nat} (p : Fin n → Bool) :
    finCount p = 0 ↔ ∀ i, p i = false := by
  unfold finCount
  rw [finSum_eq_zero_iff]
  constructor
  · intro h i
    have hi := h i
    cases hp : p i
    · rfl
    · simp [hp] at hi
  · intro h i
    rw [h i]; rfl

theorem finSum_single {n : Nat} (a : Fin n) (v : Nat) :
    finSum (fun i : Fin n => if i = a then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    simp only [finSum]
    by_cases ha : a.val < n
    · have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ a := by
        intro heq; have := congrArg Fin.val heq; dsimp at this; omega
      simp only [hne, ↓reduceIte, Nat.add_zero]
      have hcongr :
          finSum (fun i : Fin n => if (⟨i.val, by omega⟩ : Fin (n + 1)) = a then v else 0) =
          finSum (fun i : Fin n => if i = ⟨a.val, ha⟩ then v else 0) := by
        apply finSum_congr
        intro i
        by_cases hi : i.val = a.val
        · have h1 : (⟨i.val, by omega⟩ : Fin (n + 1)) = a := Fin.ext hi
          have h2 : i = ⟨a.val, ha⟩ := Fin.ext hi
          rw [ite_eq_left h1, ite_eq_left h2]
        · have h1 : (⟨i.val, by omega⟩ : Fin (n + 1)) ≠ a := fun h => hi (congrArg Fin.val h)
          have h2 : i ≠ ⟨a.val, ha⟩ := fun h => hi (congrArg Fin.val h)
          rw [ite_eq_right h1, ite_eq_right h2]
      rw [hcongr, ih ⟨a.val, ha⟩]
    · have ha_eq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = a :=
        Fin.ext (by have := a.isLt; dsimp; omega)
      simp only [ha_eq, ↓reduceIte]
      have hzero : finSum (fun i : Fin n => if (⟨i.val, by omega⟩ : Fin (n + 1)) = a then v else 0) = 0 := by
        rw [finSum_eq_zero_iff]
        intro i
        have hne : (⟨i.val, by omega⟩ : Fin (n + 1)) ≠ a := by
          intro h; have h' := congrArg Fin.val h; dsimp at h'; have := i.isLt; omega
        simp [hne]
      omega

theorem finSum_update {n : Nat} (f : Fin n → Nat) (a : Fin n) (v : Nat) :
    finSum (fun i => if i = a then v else f i) + f a = finSum f + v := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    simp only [finSum]
    by_cases ha : a.val < n
    · have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ a := by
        intro h; have h' := congrArg Fin.val h; dsimp at h'; omega
      simp only [hne, ↓reduceIte]
      have hsub := ih (fun i : Fin n => f ⟨i.val, by omega⟩) ⟨a.val, ha⟩
      have hcongr :
          finSum (fun i : Fin n => if (⟨i.val, by omega⟩ : Fin (n + 1)) = a then v else f ⟨i.val, by omega⟩) =
          finSum (fun i : Fin n => if i = ⟨a.val, ha⟩ then v else f ⟨i.val, by omega⟩) := by
        apply finSum_congr; intro i
        by_cases hi : i.val = a.val
        · have h1 : (⟨i.val, by omega⟩ : Fin (n + 1)) = a := Fin.ext hi
          have h2 : i = ⟨a.val, ha⟩ := Fin.ext hi
          rw [ite_eq_left h1, ite_eq_left h2]
        · have h1 : (⟨i.val, by omega⟩ : Fin (n + 1)) ≠ a := fun h => hi (congrArg Fin.val h)
          have h2 : i ≠ ⟨a.val, ha⟩ := fun h => hi (congrArg Fin.val h)
          rw [ite_eq_right h1, ite_eq_right h2]
      rw [hcongr]
      have hfa : f ⟨a.val, by omega⟩ = f a := rfl
      rw [hfa] at hsub
      omega
    · have ha_eq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = a :=
        Fin.ext (by have := a.isLt; dsimp; omega)
      simp only [ha_eq, ↓reduceIte]
      have hcongr :
          finSum (fun i : Fin n => if (⟨i.val, by omega⟩ : Fin (n + 1)) = a then v else f ⟨i.val, by omega⟩) =
          finSum (fun i : Fin n => f ⟨i.val, by omega⟩) := by
        apply finSum_congr; intro i
        have hne : (⟨i.val, by omega⟩ : Fin (n + 1)) ≠ a := by
          intro h; have h' := congrArg Fin.val h; dsimp at h'; have := i.isLt; omega
        simp [hne]
      rw [hcongr]
      omega

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → Nat) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_zero
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f ⟨i.val, by omega⟩ j)]
    rw [← finSum_add]

theorem finSum_le_of_pointwise {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [finSum]
    have h1 := ih (fun i => h ⟨i.val, by omega⟩)
    have h2 := h ⟨n, Nat.lt_succ_self n⟩
    omega

theorem le_finSum_at {n : Nat} (f : Fin n → Nat) (a : Fin n) : f a ≤ finSum f := by
  have h1 : finSum (fun i => if i = a then f a else 0) ≤ finSum f := by
    apply finSum_le_of_pointwise
    intro i
    by_cases hi : i = a
    · subst hi; simp
    · simp [hi]
  rw [finSum_single] at h1
  exact h1

theorem finSum_ge_two_pts {n : Nat} (f : Fin n → Nat) (a b : Fin n) (hab : a ≠ b) :
    f a + f b ≤ finSum f := by
  have h1 : finSum (fun i => (if i = a then f a else 0) + (if i = b then f b else 0)) ≤ finSum f := by
    apply finSum_le_of_pointwise
    intro i
    by_cases ha : i = a
    · subst ha
      simp [hab]
    · by_cases hb : i = b
      · subst hb; simp [ha]
      · simp [ha, hb]
  rw [finSum_add, finSum_single, finSum_single] at h1
  exact h1

theorem finCount_pos_iff {n : Nat} (p : Fin n → Bool) :
    0 < finCount p ↔ ∃ i, p i = true := by
  constructor
  · intro hpos
    by_cases hex : ∃ i, p i = true
    · exact hex
    · have hall : ∀ i, p i = false := by
        intro i
        cases hp : p i
        · rfl
        · exact False.elim (hex ⟨i, hp⟩)
      have hz := (finCount_eq_zero_iff p).mpr hall
      omega
  · rintro ⟨i, hi⟩
    have hle := le_finSum_at (fun j => if p j then 1 else 0) i
    simp [hi] at hle
    exact hle

theorem finCount_ge_two_of_two {n : Nat} (p : Fin n → Bool) {a b : Fin n}
    (hab : a ≠ b) (ha : p a = true) (hb : p b = true) : 2 ≤ finCount p := by
  have h := finSum_ge_two_pts (fun i => if p i then 1 else 0) a b hab
  simp [ha, hb] at h
  exact h

theorem finCount_eq_one_unique {n : Nat} (p : Fin n → Bool) (h1 : finCount p = 1)
    {a b : Fin n} (ha : p a = true) (hb : p b = true) : a = b := by
  by_cases hab : a = b
  · exact hab
  · have h2 := finCount_ge_two_of_two p hab ha hb
    omega

theorem finCount_ge_two_exists_other {n : Nat} (p : Fin n → Bool) (h2 : 2 ≤ finCount p) (a : Fin n) :
    ∃ b : Fin n, b ≠ a ∧ p b = true := by
  by_cases hex : ∃ b : Fin n, b ≠ a ∧ p b = true
  · exact hex
  · have hle : finCount p ≤ 1 := by
      unfold finCount
      have hpt : ∀ i, (if p i then 1 else 0) ≤ (if i = a then 1 else 0) := by
        intro i
        by_cases hia : i = a
        · subst hia; cases p i <;> simp
        · cases hp : p i
          · simp
          · exact False.elim (hex ⟨i, hia, hp⟩)
      have hs := finSum_le_of_pointwise hpt
      rw [finSum_single] at hs
      exact hs
    omega

/-- Bijection invariance of `finSum` on `Fin n`. -/
theorem finSum_bij {n : Nat} (toFun invFun : Fin n → Fin n)
    (hleft : ∀ i, invFun (toFun i) = i) (hright : ∀ j, toFun (invFun j) = j)
    (f : Fin n → Nat) :
    finSum (fun i => f (toFun i)) = finSum f := by
  -- Prove by counting each value contribution via double sum over indicators
  have h1 : finSum (fun i => f (toFun i)) =
      finSum (fun i => finSum (fun j => if toFun i = j then f j else 0)) := by
    apply finSum_congr
    intro i
    have hs := finSum_single (toFun i) (f (toFun i))
    symm
    calc finSum (fun j => if toFun i = j then f j else 0)
        = finSum (fun j => if j = toFun i then f (toFun i) else 0) := by
          apply finSum_congr; intro j
          by_cases h : j = toFun i
          · subst h; simp
          · have h' : toFun i ≠ j := fun he => h he.symm
            simp [h, h']
      _ = f (toFun i) := hs
  rw [h1, finSum_comm]
  apply finSum_congr
  intro j
  calc finSum (fun i => if toFun i = j then f j else 0)
      = finSum (fun i => if i = invFun j then f j else 0) := by
        apply finSum_congr; intro i
        by_cases h : i = invFun j
        · subst h; simp [hright j]
        · have h' : toFun i ≠ j := by
            intro he; apply h; rw [← hleft i, he]
          simp [h, h']
    _ = f j := finSum_single (invFun j) (f j)

/-- Binomial coefficients (pure Nat). -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | d + 1, k + 1 => choose d k + choose d (k + 1)

theorem choose_gt : ∀ {d k}, d < k → choose d k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => by omega
  | d + 1, k + 1, h => by
    simp only [choose]
    rw [choose_gt (by omega), choose_gt (by omega)]

theorem choose_self : ∀ d, choose d d = 1
  | 0 => rfl
  | d + 1 => by
    simp only [choose]
    rw [choose_self d, choose_gt (Nat.lt_succ_self d)]

/-- Key identity for Kelly's star lemma: `d * choose (d - 1) k = (d - k) * choose d k`. -/
theorem mul_choose_pred : ∀ d k : Nat, d * choose (d - 1) k = (d - k) * choose d k
  | 0, k => by simp
  | d + 1, 0 => by simp [choose]
  | d + 1, k + 1 => by
    have h1 := mul_choose_pred d k
    have h2 := mul_choose_pred d (k + 1)
    by_cases hd : d = 0
    · subst hd
      cases k with
      | zero => simp [choose]
      | succ k => simp [choose]
    · have hrec : choose (d + 1) (k + 1) = choose d k + choose d (k + 1) := rfl
      have hrec2 : choose d (k + 1) = choose (d - 1) k + choose (d - 1) (k + 1) := by
        cases d with
        | zero => exact False.elim (hd rfl)
        | succ d' => rfl
      rw [hrec]
      have hstep : (d + 1) * choose d (k + 1) = (d - k) * (choose d k + choose d (k + 1)) := by
        -- Prove by induction on d + k using Pascal's rule directly:
        -- Wait: simpler! Multiply Pascal identity:
        -- (d+1) * C(d, k+1) = d * C(d-1, k) + d * C(d-1, k+1) + C(d, k+1)
        --                   = (d - k) * C(d, k) + (d - (k+1)) * C(d, k+1) + C(d, k+1)
        -- Check k ≤ d vs k > d!
        by_cases hk : k < d
        · have hsub1 : (d - (k + 1)) * choose d (k + 1) + choose d (k + 1) = (d - k) * choose d (k + 1) := by
            have : d - (k + 1) + 1 = d - k := by omega
            calc (d - (k + 1)) * choose d (k + 1) + choose d (k + 1)
                = (d - (k + 1) + 1) * choose d (k + 1) := by rw [Nat.add_mul, Nat.one_mul]
              _ = (d - k) * choose d (k + 1) := by rw [this]
          calc (d + 1) * choose d (k + 1)
              = d * choose d (k + 1) + choose d (k + 1) := by rw [Nat.add_mul, Nat.one_mul]
            _ = d * (choose (d - 1) k + choose (d - 1) (k + 1)) + choose d (k + 1) := by rw [hrec2]
            _ = d * choose (d - 1) k + d * choose (d - 1) (k + 1) + choose d (k + 1) := by rw [Nat.mul_add]
            _ = (d - k) * choose d k + (d - (k + 1)) * choose d (k + 1) + choose d (k + 1) := by rw [h1, h2]
            _ = (d - k) * choose d k + ((d - (k + 1)) * choose d (k + 1) + choose d (k + 1)) := by omega
            _ = (d - k) * choose d k + (d - k) * choose d (k + 1) := by rw [hsub1]
            _ = (d - k) * (choose d k + choose d (k + 1)) := by rw [Nat.mul_add]
        · have hz : choose d (k + 1) = 0 := choose_gt (by omega)
          have hsub0 : d - k = 0 := by omega
          rw [hz, hsub0]; simp
      have hdk : d + 1 - (k + 1) = d - k := by omega
      rw [hdk]
      simpa using hstep

/-! ### Section 2: Simple graphs, edge operations, isomorphism, and edge decks -/

structure Graph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

@[ext]
theorem Graph.ext {n : Nat} {G H : Graph n} (h : ∀ u v, G.adj u v = H.adj u v) : G = H := by
  cases G; cases H; simp only [Graph.mk.injEq]
  funext u v; exact h u v

def Graph.deg {n : Nat} (G : Graph n) (u : Fin n) : Nat :=
  finCount (fun v => G.adj u v)

def Graph.degCount {n : Nat} (G : Graph n) (d : Nat) : Nat :=
  finCount (fun u => decide (G.deg u = d))

/-- Ordered-pair double sum for edge count: `2 * edgeCount G = ∑ u, G.deg u`.
    We count canonical pairs `(u, v)` with `u.val < v.val` directly. -/
def Graph.edgeCount {n : Nat} (G : Graph n) : Nat :=
  finSum (fun u => finCount (fun v => decide (u.val < v.val) && G.adj u v))

/-- Unordered pair `(u, v)` deletion (no-op if `u = v`). -/
def Graph.delPair {n : Nat} (G : Graph n) (u v : Fin n) : Graph n where
  adj x y :=
    if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then false else G.adj x y
  symm x y := by
    by_cases h : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
    · have h' : (y = u ∧ x = v) ∨ (y = v ∧ x = u) := by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨h2, h1⟩
      simp [h, h']
    · have h' : ¬ ((y = u ∧ x = v) ∨ (y = v ∧ x = u)) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact h (Or.inr ⟨h2, h1⟩)
        · exact h (Or.inl ⟨h2, h1⟩)
      simp [h, h', G.symm x y]
  loopless x := by
    by_cases h : (x = u ∧ x = v) ∨ (x = v ∧ x = u)
    · simp [h]
    · simp [h, G.loopless x]

/-- Unordered pair `(u, v)` addition (requires `u ≠ v` to preserve looplessness). -/
def Graph.addPair {n : Nat} (G : Graph n) (u v : Fin n) (hne : u ≠ v) : Graph n where
  adj x y :=
    if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then true else G.adj x y
  symm x y := by
    by_cases h : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
    · have h' : (y = u ∧ x = v) ∨ (y = v ∧ x = u) := by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨h2, h1⟩
      simp [h, h']
    · have h' : ¬ ((y = u ∧ x = v) ∨ (y = v ∧ x = u)) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact h (Or.inr ⟨h2, h1⟩)
        · exact h (Or.inl ⟨h2, h1⟩)
      simp [h, h', G.symm x y]
  loopless x := by
    have h : ¬ ((x = u ∧ x = v) ∨ (x = v ∧ x = u)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hne (h1.symm.trans h2)
      · exact hne (h2.symm.trans h1)
    simp [h, G.loopless x]

theorem Graph.delPair_comm {n : Nat} (G : Graph n) (u v : Fin n) :
    G.delPair u v = G.delPair v u := by
  ext x y
  simp only [Graph.delPair]
  by_cases h : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  · have h' : (x = v ∧ y = u) ∨ (x = u ∧ y = v) := h.symm
    simp [h, h']
  · have h' : ¬ ((x = v ∧ y = u) ∨ (x = u ∧ y = v)) := fun hp => h hp.symm
    simp [h, h']

theorem Graph.addPair_comm {n : Nat} (G : Graph n) (u v : Fin n) (hne : u ≠ v) :
    G.addPair u v hne = G.addPair v u hne.symm := by
  ext x y
  simp only [Graph.addPair]
  by_cases h : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  · have h' : (x = v ∧ y = u) ∨ (x = u ∧ y = v) := h.symm
    simp [h, h']
  · have h' : ¬ ((x = v ∧ y = u) ∨ (x = u ∧ y = v)) := fun hp => h hp.symm
    simp [h, h']

theorem Graph.addPair_delPair {n : Nat} (G : Graph n) {u v : Fin n} (hadj : G.adj u v = true) :
    (G.delPair u v).addPair u v (by intro h; subst h; rw [G.loopless] at hadj; cases hadj) = G := by
  ext x y
  simp only [Graph.addPair, Graph.delPair]
  by_cases h : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  · simp only [h, ↓reduceIte]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj.symm
    · rw [G.symm]; exact hadj.symm
  · simp [h]

theorem Graph.delPair_addPair {n : Nat} (G : Graph n) {u v : Fin n} (hne : u ≠ v)
    (hnadj : G.adj u v = false) :
    (G.addPair u v hne).delPair u v = G := by
  ext x y
  simp only [Graph.addPair, Graph.delPair]
  by_cases h : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  · simp only [h, ↓reduceIte]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnadj.symm
    · rw [G.symm]; exact hnadj.symm
  · simp [h]

/-- Degree change under deleting an existing edge `uv`. -/
theorem Graph.deg_delPair {n : Nat} (G : Graph n) {u v : Fin n} (hadj : G.adj u v = true) (w : Fin n) :
    (G.delPair u v).deg w = if w = u ∨ w = v then G.deg w - 1 else G.deg w := by
  have huv : u ≠ v := by intro h; subst h; rw [G.loopless] at hadj; cases hadj
  by_cases hwu : w = u
  · subst hwu
    simp only [true_or, ↓reduceIte]
    have hupd := finSum_update (fun y => if G.adj w y = true then 1 else 0) v 0
    have hcongr :
        (G.delPair w v).deg w =
        finSum (fun y => if y = v then 0 else if G.adj w y = true then 1 else 0) := by
      unfold Graph.deg finCount
      apply finSum_congr; intro y
      simp only [Graph.delPair]
      by_cases hyv : y = v
      · subst hyv; simp
      · have hcond : ¬ ((w = w ∧ y = v) ∨ (w = v ∧ y = w)) := by
          rintro (⟨_, h2⟩ | ⟨h1, _⟩)
          · exact hyv h2
          · exact huv h1
        simp [hyv, huv]
    rw [hcongr]
    change finSum (fun y => if y = v then 0 else if G.adj w y = true then 1 else 0) +
        (if G.adj w v = true then 1 else 0) = G.deg w + 0 at hupd
    simp only [hadj, ↓reduceIte] at hupd
    omega
  · by_cases hwv : w = v
    · subst hwv
      simp only [or_true, ↓reduceIte]
      have hvu : G.adj w u = true := by rw [G.symm]; exact hadj
      have hupd := finSum_update (fun y => if G.adj w y = true then 1 else 0) u 0
      have hcongr :
          (G.delPair u w).deg w =
          finSum (fun y => if y = u then 0 else if G.adj w y = true then 1 else 0) := by
        unfold Graph.deg finCount
        apply finSum_congr; intro y
        simp only [Graph.delPair]
        by_cases hyu : y = u
        · subst hyu; simp
        · have hcond : ¬ ((w = u ∧ y = w) ∨ (w = w ∧ y = u)) := by
            rintro (⟨h1, _⟩ | ⟨_, h2⟩)
            · exact huv h1.symm
            · exact hyu h2
          simp [hyu, huv.symm]
      rw [hcongr]
      change finSum (fun y => if y = u then 0 else if G.adj w y = true then 1 else 0) +
          (if G.adj w u = true then 1 else 0) = G.deg w + 0 at hupd
      simp only [hvu, ↓reduceIte] at hupd
      omega
    · have hnot : ¬ (w = u ∨ w = v) := by rintro (h | h); exact hwu h; exact hwv h
      simp only [hnot, ↓reduceIte]
      unfold Graph.deg
      apply finCount_congr; intro y
      simp only [Graph.delPair]
      have hcond : ¬ ((w = u ∧ y = v) ∨ (w = v ∧ y = u)) := by
        rintro (⟨h1, _⟩ | ⟨h1, _⟩); exact hwu h1; exact hwv h1
      simp [hcond]

/-- Degree change under adding a missing edge `uv`. -/
theorem Graph.deg_addPair {n : Nat} (G : Graph n) {u v : Fin n} (hne : u ≠ v)
    (hnadj : G.adj u v = false) (w : Fin n) :
    (G.addPair u v hne).deg w = if w = u ∨ w = v then G.deg w + 1 else G.deg w := by
  have hback := Graph.deg_delPair (G.addPair u v hne) (u := u) (v := v) (by simp [Graph.addPair]) w
  rw [Graph.delPair_addPair G hne hnadj] at hback
  by_cases hw : w = u ∨ w = v
  · simp only [hw, ↓reduceIte] at hback ⊢
    have hpos : 0 < (G.addPair u v hne).deg w := by
      unfold Graph.deg
      rw [finCount_pos_iff]
      rcases hw with rfl | rfl
      · exact ⟨v, by simp [Graph.addPair]⟩
      · exact ⟨u, by simp [Graph.addPair]⟩
    omega
  · simp only [hw, ↓reduceIte] at hback ⊢
    exact hback.symm

/-- Graph isomorphism. -/
structure Iso {n : Nat} (G H : Graph n) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ u, invFun (toFun u) = u
  right_inv : ∀ v, toFun (invFun v) = v
  map_adj : ∀ u v, H.adj (toFun u) (toFun v) = G.adj u v

def Iso.refl {n : Nat} (G : Graph n) : Iso G G where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_adj _ _ := rfl

def Iso.symm {n : Nat} {G H : Graph n} (φ : Iso G H) : Iso H G where
  toFun := φ.invFun
  invFun := φ.toFun
  left_inv := φ.right_inv
  right_inv := φ.left_inv
  map_adj u v := by
    have h := φ.map_adj (φ.invFun u) (φ.invFun v)
    rw [φ.right_inv u, φ.right_inv v] at h
    exact h.symm

def Iso.trans {n : Nat} {G H K : Graph n} (φ : Iso G H) (ψ : Iso H K) : Iso G K where
  toFun u := ψ.toFun (φ.toFun u)
  invFun w := φ.invFun (ψ.invFun w)
  left_inv u := by simp [ψ.left_inv, φ.left_inv]
  right_inv w := by simp [φ.right_inv, ψ.right_inv]
  map_adj u v := by rw [ψ.map_adj, φ.map_adj]

theorem Iso.injective {n : Nat} {G H : Graph n} (φ : Iso G H) {u v : Fin n}
    (h : φ.toFun u = φ.toFun v) : u = v := by
  have := congrArg φ.invFun h
  simpa [φ.left_inv] using this

theorem Iso.map_deg {n : Nat} {G H : Graph n} (φ : Iso G H) (u : Fin n) :
    H.deg (φ.toFun u) = G.deg u := by
  unfold Graph.deg finCount
  rw [← finSum_bij φ.toFun φ.invFun φ.left_inv φ.right_inv (fun v => if H.adj (φ.toFun u) v then 1 else 0)]
  apply finSum_congr
  intro v
  rw [φ.map_adj u v]

theorem Iso.map_degCount {n : Nat} {G H : Graph n} (φ : Iso G H) (d : Nat) :
    H.degCount d = G.degCount d := by
  unfold Graph.degCount finCount
  rw [← finSum_bij φ.toFun φ.invFun φ.left_inv φ.right_inv (fun v => if decide (H.deg v = d) then 1 else 0)]
  apply finSum_congr
  intro u
  rw [φ.map_deg u]

def Iso.map_delPair {n : Nat} {G H : Graph n} (φ : Iso G H) (u v : Fin n) :
    Iso (G.delPair u v) (H.delPair (φ.toFun u) (φ.toFun v)) where
  toFun := φ.toFun
  invFun := φ.invFun
  left_inv := φ.left_inv
  right_inv := φ.right_inv
  map_adj x y := by
    simp only [Graph.delPair]
    by_cases h : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
    · have h' : (φ.toFun x = φ.toFun u ∧ φ.toFun y = φ.toFun v) ∨
                (φ.toFun x = φ.toFun v ∧ φ.toFun y = φ.toFun u) := by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      simp [h, h']
    · have h' : ¬ ((φ.toFun x = φ.toFun u ∧ φ.toFun y = φ.toFun v) ∨
                   (φ.toFun x = φ.toFun v ∧ φ.toFun y = φ.toFun u)) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact h (Or.inl ⟨φ.injective h1, φ.injective h2⟩)
        · exact h (Or.inr ⟨φ.injective h1, φ.injective h2⟩)
      simp [h, h', φ.map_adj x y]

def Iso.map_addPair {n : Nat} {G H : Graph n} (φ : Iso G H) (u v : Fin n) (hne : u ≠ v) :
    Iso (G.addPair u v hne) (H.addPair (φ.toFun u) (φ.toFun v) (fun he => hne (φ.injective he))) where
  toFun := φ.toFun
  invFun := φ.invFun
  left_inv := φ.left_inv
  right_inv := φ.right_inv
  map_adj x y := by
    simp only [Graph.addPair]
    by_cases h : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
    · have h' : (φ.toFun x = φ.toFun u ∧ φ.toFun y = φ.toFun v) ∨
                (φ.toFun x = φ.toFun v ∧ φ.toFun y = φ.toFun u) := by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      simp [h, h']
    · have h' : ¬ ((φ.toFun x = φ.toFun u ∧ φ.toFun y = φ.toFun v) ∨
                   (φ.toFun x = φ.toFun v ∧ φ.toFun y = φ.toFun u)) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact h (Or.inl ⟨φ.injective h1, φ.injective h2⟩)
        · exact h (Or.inr ⟨φ.injective h1, φ.injective h2⟩)
      simp [h, h', φ.map_adj x y]

/-- Canonical unordered edge (pair `(u, v)` with `u.val < v.val`). -/
abbrev Edge (n : Nat) := { p : Fin n × Fin n // p.1.val < p.2.val }

def mkEdge {n : Nat} (u v : Fin n) (hne : u ≠ v) : Edge n :=
  if h : u.val < v.val then
    ⟨(u, v), h⟩
  else
    ⟨(v, u), by
      have hne_v : u.val ≠ v.val := fun he => hne (Fin.ext he)
      dsimp; omega⟩

def Graph.hasEdge {n : Nat} (G : Graph n) (e : Edge n) : Bool :=
  G.adj e.val.1 e.val.2

def Graph.delEdge {n : Nat} (G : Graph n) (e : Edge n) : Graph n :=
  G.delPair e.val.1 e.val.2

def Graph.addEdge {n : Nat} (G : Graph n) (e : Edge n) : Graph n :=
  G.addPair e.val.1 e.val.2 (fun h => by have := congrArg Fin.val h; have := e.property; omega)

theorem Graph.hasEdge_mkEdge {n : Nat} (G : Graph n) (u v : Fin n) (hne : u ≠ v) :
    G.hasEdge (mkEdge u v hne) = G.adj u v := by
  unfold Graph.hasEdge mkEdge
  split
  · rfl
  · exact G.symm v u

theorem Graph.delEdge_mkEdge {n : Nat} (G : Graph n) (u v : Fin n) (hne : u ≠ v) :
    G.delEdge (mkEdge u v hne) = G.delPair u v := by
  unfold Graph.delEdge mkEdge
  split
  · rfl
  · exact G.delPair_comm v u

/-- Exact unlabeled spanning edge-deck equality:
    there is a bijection between the edge sets of `G` and `H` matching isomorphic cards. -/
structure EdgeDeckEq {n : Nat} (G H : Graph n) where
  bij : { e : Edge n // G.hasEdge e = true } → { f : Edge n // H.hasEdge f = true }
  inv : { f : Edge n // H.hasEdge f = true } → { e : Edge n // G.hasEdge e = true }
  left_inv : ∀ e, inv (bij e) = e
  right_inv : ∀ f, bij (inv f) = f
  card_iso : ∀ e, Nonempty (Iso (G.delEdge e.val) (H.delEdge (bij e).val))

def EdgeDeckEq.symm {n : Nat} {G H : Graph n} (D : EdgeDeckEq G H) : EdgeDeckEq H G where
  bij := D.inv
  inv := D.bij
  left_inv := D.right_inv
  right_inv := D.left_inv
  card_iso f := by
    have ⟨φ⟩ := D.card_iso (D.inv f)
    rw [D.right_inv f] at φ
    exact ⟨φ.symm⟩

/-! ### Section 3: Summing an isomorphism-invariant function over the edge deck -/

/-- Sum of `F (G.delPair u v)` over all ordered adjacent pairs `(u, v)` (equals twice the edge-deck sum). -/
def deckDoubleSum {n : Nat} (G : Graph n) (F : Graph n → Nat) : Nat :=
  finSum (fun u => finSum (fun v => if G.adj u v then F (G.delPair u v) else 0))

/-- Sum of `F (G.delEdge e)` over all edges `e` of `G` (canonical `u < v` order). -/
def deckSum {n : Nat} (G : Graph n) (F : Graph n → Nat) : Nat :=
  finSum (fun u => finSum (fun v =>
    if decide (u.val < v.val) && G.adj u v then F (G.delPair u v) else 0))

theorem deckDoubleSum_eq_two_mul_deckSum {n : Nat} (G : Graph n) (F : Graph n → Nat) :
    deckDoubleSum G F = 2 * deckSum G F := by
  unfold deckDoubleSum deckSum
  have hsplit :
      finSum (fun u => finSum (fun v => if G.adj u v then F (G.delPair u v) else 0)) =
      finSum (fun u => finSum (fun v =>
        (if decide (u.val < v.val) && G.adj u v then F (G.delPair u v) else 0) +
        (if decide (v.val < u.val) && G.adj u v then F (G.delPair u v) else 0))) := by
    apply finSum_congr; intro u
    apply finSum_congr; intro v
    cases hadj : G.adj u v
    · simp
    · have hne : u ≠ v := by intro h; subst h; rw [G.loopless] at hadj; cases hadj
      have hne_v : u.val ≠ v.val := fun h => hne (Fin.ext h)
      by_cases hlt : u.val < v.val
      · have hgt : ¬ (v.val < u.val) := by omega
        simp [hlt, hgt]
      · have hgt : v.val < u.val := by omega
        simp [hlt, hgt]
  rw [hsplit]
  have hadd :
      finSum (fun u => finSum (fun v =>
        (if decide (u.val < v.val) && G.adj u v then F (G.delPair u v) else 0) +
        (if decide (v.val < u.val) && G.adj u v then F (G.delPair u v) else 0))) =
      finSum (fun u => finSum (fun v =>
        if decide (u.val < v.val) && G.adj u v then F (G.delPair u v) else 0)) +
      finSum (fun u => finSum (fun v =>
        if decide (v.val < u.val) && G.adj u v then F (G.delPair u v) else 0)) := by
    rw [← finSum_add]
    apply finSum_congr; intro u
    exact finSum_add _ _
  rw [hadd]
  have hswap :
      finSum (fun u => finSum (fun v =>
        if decide (v.val < u.val) && G.adj u v then F (G.delPair u v) else 0)) =
      finSum (fun u => finSum (fun v =>
        if decide (u.val < v.val) && G.adj u v then F (G.delPair u v) else 0)) := by
    rw [finSum_comm]
    apply finSum_congr; intro u
    apply finSum_congr; intro v
    rw [G.symm v u, G.delPair_comm v u]
  rw [hswap]
  omega

theorem finSum4_swap {n : Nat} (g : Fin n → Fin n → Fin n → Fin n → Nat) :
    finSum (fun u => finSum (fun v => finSum (fun a => finSum (fun b => g u v a b)))) =
    finSum (fun a => finSum (fun b => finSum (fun u => finSum (fun v => g u v a b)))) := by
  -- Swap (v, a) inside u, then (u, a), then (v, b) inside (a, u), then (u, b) inside a
  have step1 : ∀ u,
      finSum (fun v => finSum (fun a => finSum (fun b => g u v a b))) =
      finSum (fun a => finSum (fun v => finSum (fun b => g u v a b))) :=
    fun u => finSum_comm (fun v a => finSum (fun b => g u v a b))
  calc finSum (fun u => finSum (fun v => finSum (fun a => finSum (fun b => g u v a b))))
      = finSum (fun u => finSum (fun a => finSum (fun v => finSum (fun b => g u v a b)))) :=
        finSum_congr step1
    _ = finSum (fun a => finSum (fun u => finSum (fun v => finSum (fun b => g u v a b)))) :=
        finSum_comm (fun u a => finSum (fun v => finSum (fun b => g u v a b)))
    _ = finSum (fun a => finSum (fun u => finSum (fun b => finSum (fun v => g u v a b)))) :=
        finSum_congr (fun a => finSum_congr (fun u => finSum_comm (fun v b => g u v a b)))
    _ = finSum (fun a => finSum (fun b => finSum (fun u => finSum (fun v => g u v a b)))) :=
        finSum_congr (fun a => finSum_comm (fun u b => finSum (fun v => g u v a b)))

/-- Key invariance theorem: any isomorphism-invariant `F : Graph n → Nat` has the exact same
    sum over the edge decks of `G` and `H` whenever `EdgeDeckEq G H`. -/
theorem deckSum_eq_of_edgeDeckEq {n : Nat} {G H : Graph n} (D : EdgeDeckEq G H)
    (F : Graph n → Nat) (hF : ∀ X Y : Graph n, Iso X Y → F X = F Y) :
    deckSum G F = deckSum H F := by
  unfold deckSum
  let K : Fin n → Fin n → Fin n → Fin n → Nat := fun u v a b =>
    if hG : u.val < v.val ∧ G.adj u v = true then
      let f := D.bij ⟨⟨(u, v), hG.1⟩, hG.2⟩
      if a = f.val.val.1 ∧ b = f.val.val.2 then F (H.delPair a b) else 0
    else 0
  have hlhs :
      finSum (fun u => finSum (fun v =>
        if decide (u.val < v.val) && G.adj u v then F (G.delPair u v) else 0)) =
      finSum (fun u => finSum (fun v => finSum (fun a => finSum (fun b => K u v a b)))) := by
    apply finSum_congr; intro u
    apply finSum_congr; intro v
    by_cases hG : u.val < v.val ∧ G.adj u v = true
    · simp only [hG.1, hG.2, decide_true, Bool.and_self, ↓reduceIte]
      let e : { e : Edge n // G.hasEdge e = true } := ⟨⟨(u, v), hG.1⟩, hG.2⟩
      let f := D.bij e
      have ⟨φ⟩ := D.card_iso e
      have hFeq : F (G.delPair u v) = F (H.delPair f.val.val.1 f.val.val.2) := hF _ _ φ
      rw [hFeq]
      symm
      calc finSum (fun a => finSum (fun b => K u v a b))
          = finSum (fun a => finSum (fun b =>
              if a = f.val.val.1 ∧ b = f.val.val.2 then F (H.delPair a b) else 0)) := by
            apply finSum_congr; intro a; apply finSum_congr; intro b
            simp [K, hG, f, e]
        _ = finSum (fun a => if a = f.val.val.1 then F (H.delPair f.val.val.1 f.val.val.2) else 0) := by
            apply finSum_congr; intro a
            by_cases ha : a = f.val.val.1
            · subst ha
              simp only [true_and, ↓reduceIte]
              have hs : finSum (fun b => if b = f.val.val.2 then F (H.delPair f.val.val.1 b) else 0) =
                  finSum (fun b => if b = f.val.val.2 then F (H.delPair f.val.val.1 f.val.val.2) else 0) := by
                apply finSum_congr; intro b; by_cases hb : b = f.val.val.2 <;> simp [hb]
              rw [hs, finSum_single]
            · simp [ha, finSum_zero]
        _ = F (H.delPair f.val.val.1 f.val.val.2) := finSum_single _ _
    · have hb : (decide (u.val < v.val) && G.adj u v) = false := by
        cases h1 : decide (u.val < v.val)
        · rfl
        · cases h2 : G.adj u v
          · rfl
          · exact False.elim (hG ⟨of_decide_eq_true h1, h2⟩)
      simp only [hb, ↓reduceIte, Bool.false_eq_true]
      symm
      rw [finSum_eq_zero_iff]; intro a
      rw [finSum_eq_zero_iff]; intro b
      simp [K, hG]
  have hrhs :
      finSum (fun a => finSum (fun b => finSum (fun u => finSum (fun v => K u v a b)))) =
      finSum (fun a => finSum (fun b =>
        if decide (a.val < b.val) && H.adj a b then F (H.delPair a b) else 0)) := by
    apply finSum_congr; intro a
    apply finSum_congr; intro b
    by_cases hH : a.val < b.val ∧ H.adj a b = true
    · simp only [hH.1, hH.2, decide_true, Bool.and_self, ↓reduceIte]
      let f : { f : Edge n // H.hasEdge f = true } := ⟨⟨(a, b), hH.1⟩, hH.2⟩
      let e := D.inv f
      have hKmatch : ∀ u v, K u v a b =
          if u = e.val.val.1 ∧ v = e.val.val.2 then F (H.delPair a b) else 0 := by
        intro u v
        by_cases hG : u.val < v.val ∧ G.adj u v = true
        · dsimp only [K]
          rw [dite_eq_left hG]
          let e' : { e : Edge n // G.hasEdge e = true } := ⟨⟨(u, v), hG.1⟩, hG.2⟩
          by_cases hmatch : a = (D.bij e').val.val.1 ∧ b = (D.bij e').val.val.2
          · have hfeq : D.bij e' = f := by
              apply Subtype.ext; apply Subtype.ext; apply Prod.ext
              · exact hmatch.1.symm
              · exact hmatch.2.symm
            have heeq : e' = e := by
              calc e' = D.inv (D.bij e') := (D.left_inv e').symm
                _ = D.inv f := congrArg D.inv hfeq
                _ = e := rfl
            have huv : u = e.val.val.1 ∧ v = e.val.val.2 := by
              constructor
              · exact congrArg (fun x => x.val.val.1) heeq
              · exact congrArg (fun x => x.val.val.2) heeq
            rw [ite_eq_left hmatch, ite_eq_left huv]
          · have hnotuv : ¬ (u = e.val.val.1 ∧ v = e.val.val.2) := by
              rintro ⟨rfl, rfl⟩
              have heeq : e' = e := by
                apply Subtype.ext; apply Subtype.ext; rfl
              have hbij : D.bij e' = f := by
                rw [heeq]; exact D.right_inv f
              exact hmatch ⟨congrArg (fun x => x.val.val.1) hbij.symm,
                            congrArg (fun x => x.val.val.2) hbij.symm⟩
            rw [ite_eq_right hmatch, ite_eq_right hnotuv]
        · have hnotuv : ¬ (u = e.val.val.1 ∧ v = e.val.val.2) := by
            rintro ⟨rfl, rfl⟩
            exact hG ⟨e.val.property, e.property⟩
          dsimp only [K]
          rw [dite_eq_right hG, ite_eq_right hnotuv]
      calc finSum (fun u => finSum (fun v => K u v a b))
          = finSum (fun u => finSum (fun v =>
              if u = e.val.val.1 ∧ v = e.val.val.2 then F (H.delPair a b) else 0)) := by
            apply finSum_congr; intro u; apply finSum_congr; intro v; exact hKmatch u v
        _ = finSum (fun u => if u = e.val.val.1 then F (H.delPair a b) else 0) := by
            apply finSum_congr; intro u
            by_cases hu : u = e.val.val.1
            · subst hu; simp only [true_and, ↓reduceIte]; exact finSum_single _ _
            · simp [hu, finSum_zero]
        _ = F (H.delPair a b) := finSum_single _ _
    · have hb : (decide (a.val < b.val) && H.adj a b) = false := by
        cases h1 : decide (a.val < b.val)
        · rfl
        · cases h2 : H.adj a b
          · rfl
          · exact False.elim (hH ⟨of_decide_eq_true h1, h2⟩)
      simp only [hb, ↓reduceIte, Bool.false_eq_true]
      rw [finSum_eq_zero_iff]; intro u
      rw [finSum_eq_zero_iff]; intro v
      by_cases hG : u.val < v.val ∧ G.adj u v = true
      · dsimp only [K]
        rw [dite_eq_left hG]
        let f := D.bij ⟨⟨(u, v), hG.1⟩, hG.2⟩
        have hnot : ¬ (a = f.val.val.1 ∧ b = f.val.val.2) := by
          rintro ⟨rfl, rfl⟩
          exact hH ⟨f.val.property, f.property⟩
        exact ite_eq_right hnot
      · dsimp only [K]
        exact dite_eq_right hG
  rw [hlhs, finSum4_swap K, hrhs]

theorem edgeCount_eq_deckSum_one {n : Nat} (G : Graph n) :
    G.edgeCount = deckSum G (fun _ => 1) := by
  rfl

theorem edgeCount_eq_of_edgeDeckEq {n : Nat} {G H : Graph n} (D : EdgeDeckEq G H) :
    G.edgeCount = H.edgeCount := by
  rw [edgeCount_eq_deckSum_one, edgeCount_eq_deckSum_one]
  exact deckSum_eq_of_edgeDeckEq D (fun _ => 1) (fun _ _ _ => rfl)

theorem Graph.deg_le_edgeCount {n : Nat} (G : Graph n) (u : Fin n) :
    G.deg u ≤ G.edgeCount := by
  have h1 : G.deg u =
      finCount (fun v => decide (u.val < v.val) && G.adj u v) +
      finCount (fun v => decide (v.val < u.val) && G.adj u v) := by
    unfold Graph.deg finCount
    rw [← finSum_add]
    apply finSum_congr; intro v
    cases hadj : G.adj u v
    · simp [hadj]
    · have hne : u ≠ v := by intro h; subst h; rw [G.loopless] at hadj; cases hadj
      have hne_v : u.val ≠ v.val := fun h => hne (Fin.ext h)
      by_cases hlt : u.val < v.val
      · have hgt : ¬ (v.val < u.val) := by omega
        simp [hadj, hlt, hgt]
      · have hgt : v.val < u.val := by omega
        simp [hadj, hlt, hgt]
  -- Even faster: compare against ∑_a ∑_b [a < b ∧ adj a b]!
  have hle :
      finSum (fun a => finSum (fun b =>
        (if a = u then (if decide (u.val < b.val) && G.adj u b then 1 else 0) else 0) +
        (if b = u then (if decide (a.val < u.val) && G.adj u a then 1 else 0) else 0))) ≤
      G.edgeCount := by
    unfold Graph.edgeCount finCount
    apply finSum_le_of_pointwise; intro a
    apply finSum_le_of_pointwise; intro b
    by_cases hau : a = u
    · subst hau
      by_cases hbu : b = a
      · subst hbu; simp [G.loopless]
      · simp [hbu]
    · by_cases hbu : b = u
      · subst hbu
        simp only [hau, ↓reduceIte, Nat.zero_add]
        rw [G.symm b a]
        exact Nat.le_refl _
      · simp [hau, hbu]
  have heval :
      finSum (fun a => finSum (fun b =>
        (if a = u then (if decide (u.val < b.val) && G.adj u b then 1 else 0) else 0) +
        (if b = u then (if decide (a.val < u.val) && G.adj u a then 1 else 0) else 0))) =
      G.deg u := by
    have hsplit :
        finSum (fun a => finSum (fun b =>
          (if a = u then (if decide (u.val < b.val) && G.adj u b then 1 else 0) else 0) +
          (if b = u then (if decide (a.val < u.val) && G.adj u a then 1 else 0) else 0))) =
        finSum (fun a => finSum (fun b =>
          if a = u then (if decide (u.val < b.val) && G.adj u b then 1 else 0) else 0)) +
        finSum (fun a => finSum (fun b =>
          if b = u then (if decide (a.val < u.val) && G.adj u a then 1 else 0) else 0)) := by
      rw [← finSum_add]
      apply finSum_congr; intro a; exact finSum_add _ _
    rw [hsplit]
    have hp1 :
        finSum (fun a => finSum (fun b =>
          if a = u then (if decide (u.val < b.val) && G.adj u b then 1 else 0) else 0)) =
        finCount (fun b => decide (u.val < b.val) && G.adj u b) := by
      have hc : ∀ a,
          finSum (fun b => if a = u then (if decide (u.val < b.val) && G.adj u b then 1 else 0) else 0) =
          if a = u then finCount (fun b => decide (u.val < b.val) && G.adj u b) else 0 := by
        intro a; by_cases ha : a = u
        · subst ha; simp [finCount]
        · simp [ha, finSum_zero]
      rw [finSum_congr hc, finSum_single]
    have hp2 :
        finSum (fun a => finSum (fun b =>
          if b = u then (if decide (a.val < u.val) && G.adj u a then 1 else 0) else 0)) =
        finCount (fun a => decide (a.val < u.val) && G.adj u a) := by
      unfold finCount
      apply finSum_congr; intro a
      exact finSum_single u _
    rw [hp1, hp2, ← h1]
  omega

theorem deg_lt_edgeCount_of_missed_edge {n : Nat} (G : Graph n) (u a b : Fin n)
    (hadj : G.adj a b = true) (ha : a ≠ u) (hb : b ≠ u) :
    G.deg u < G.edgeCount := by
  have hab : a ≠ b := by intro h; subst h; rw [G.loopless] at hadj; cases hadj
  let e := mkEdge a b hab
  have he_adj : G.adj e.val.1 e.val.2 = true := by
    have := G.hasEdge_mkEdge a b hab
    unfold Graph.hasEdge at this
    rw [this]; exact hadj
  have he_lt : e.val.1.val < e.val.2.val := e.property
  have he1 : e.val.1 ≠ u := by
    dsimp only [e, mkEdge]; split
    · exact ha
    · exact hb
  have he2 : e.val.2 ≠ u := by
    dsimp only [e, mkEdge]; split
    · exact hb
    · exact ha
  -- Repeat deg_le_edgeCount adding +1 strictly at (e.1, e.2)!
  have h1 : G.deg u =
      finCount (fun v => decide (u.val < v.val) && G.adj u v) +
      finCount (fun v => decide (v.val < u.val) && G.adj u v) := by
    unfold Graph.deg finCount
    rw [← finSum_add]
    apply finSum_congr; intro v
    cases hadjv : G.adj u v
    · simp [hadjv]
    · have hne : u ≠ v := by intro h; subst h; rw [G.loopless] at hadjv; cases hadjv
      have hne_v : u.val ≠ v.val := fun h => hne (Fin.ext h)
      by_cases hlt : u.val < v.val
      · have hgt : ¬ (v.val < u.val) := by omega
        simp [hadjv, hlt, hgt]
      · have hgt : v.val < u.val := by omega
        simp [hadjv, hlt, hgt]
  have hle :
      finSum (fun x => finSum (fun y =>
        ((if x = u then (if decide (u.val < y.val) && G.adj u y then 1 else 0) else 0) +
         (if y = u then (if decide (x.val < u.val) && G.adj u x then 1 else 0) else 0)) +
        (if x = e.val.1 ∧ y = e.val.2 then 1 else 0))) ≤
      G.edgeCount := by
    unfold Graph.edgeCount finCount
    apply finSum_le_of_pointwise; intro x
    apply finSum_le_of_pointwise; intro y
    by_cases hxe : x = e.val.1 ∧ y = e.val.2
    · rcases hxe with ⟨rfl, rfl⟩
      simp [he1, he2, he_lt, he_adj]
    · simp only [hxe, ↓reduceIte, Nat.add_zero]
      by_cases hxu : x = u
      · subst hxu
        by_cases hyu : y = x
        · subst hyu; simp [G.loopless]
        · simp [hyu]
      · by_cases hyu : y = u
        · subst hyu
          simp only [hxu, ↓reduceIte, Nat.zero_add]
          rw [G.symm y x]
          exact Nat.le_refl _
        · simp [hxu, hyu]
  have heval1 :
      finSum (fun x => finSum (fun y =>
        (if x = u then (if decide (u.val < y.val) && G.adj u y then 1 else 0) else 0) +
        (if y = u then (if decide (x.val < u.val) && G.adj u x then 1 else 0) else 0))) =
      G.deg u := by
    have hsplit :
        finSum (fun x => finSum (fun y =>
          (if x = u then (if decide (u.val < y.val) && G.adj u y then 1 else 0) else 0) +
          (if y = u then (if decide (x.val < u.val) && G.adj u x then 1 else 0) else 0))) =
        finSum (fun x => finSum (fun y =>
          if x = u then (if decide (u.val < y.val) && G.adj u y then 1 else 0) else 0)) +
        finSum (fun x => finSum (fun y =>
          if y = u then (if decide (x.val < u.val) && G.adj u x then 1 else 0) else 0)) := by
      rw [← finSum_add]; apply finSum_congr; intro x; exact finSum_add _ _
    rw [hsplit]
    have hp1 :
        finSum (fun x => finSum (fun y =>
          if x = u then (if decide (u.val < y.val) && G.adj u y then 1 else 0) else 0)) =
        finCount (fun y => decide (u.val < y.val) && G.adj u y) := by
      have hc : ∀ x,
          finSum (fun y => if x = u then (if decide (u.val < y.val) && G.adj u y then 1 else 0) else 0) =
          if x = u then finCount (fun y => decide (u.val < y.val) && G.adj u y) else 0 := by
        intro x; by_cases hx : x = u
        · subst hx; simp [finCount]
        · simp [hx, finSum_zero]
      rw [finSum_congr hc, finSum_single]
    have hp2 :
        finSum (fun x => finSum (fun y =>
          if y = u then (if decide (x.val < u.val) && G.adj u x then 1 else 0) else 0)) =
        finCount (fun x => decide (x.val < u.val) && G.adj u x) := by
      unfold finCount; apply finSum_congr; intro x; exact finSum_single u _
    rw [hp1, hp2, ← h1]
  have heval2 :
      finSum (fun x => finSum (fun y => if x = e.val.1 ∧ y = e.val.2 then 1 else 0)) = 1 := by
    have hc : ∀ x,
        finSum (fun y => if x = e.val.1 ∧ y = e.val.2 then 1 else 0) =
        if x = e.val.1 then 1 else 0 := by
      intro x; by_cases hx : x = e.val.1
      · subst hx; simp only [true_and, ↓reduceIte]; exact finSum_single e.val.2 1
      · simp [hx, finSum_zero]
    rw [finSum_congr hc, finSum_single]
  have hsum_add :
      finSum (fun x => finSum (fun y =>
        ((if x = u then (if decide (u.val < y.val) && G.adj u y then 1 else 0) else 0) +
         (if y = u then (if decide (x.val < u.val) && G.adj u x then 1 else 0) else 0)) +
        (if x = e.val.1 ∧ y = e.val.2 then 1 else 0))) =
      G.deg u + 1 := by
    calc finSum (fun x => finSum (fun y =>
          ((if x = u then (if decide (u.val < y.val) && G.adj u y then 1 else 0) else 0) +
           (if y = u then (if decide (x.val < u.val) && G.adj u x then 1 else 0) else 0)) +
          (if x = e.val.1 ∧ y = e.val.2 then 1 else 0)))
        = finSum (fun x => finSum (fun y =>
            (if x = u then (if decide (u.val < y.val) && G.adj u y then 1 else 0) else 0) +
            (if y = u then (if decide (x.val < u.val) && G.adj u x then 1 else 0) else 0))) +
          finSum (fun x => finSum (fun y => if x = e.val.1 ∧ y = e.val.2 then 1 else 0)) := by
            rw [← finSum_add]
            apply finSum_congr; intro x; exact finSum_add _ _
      _ = G.deg u + 1 := by rw [heval1, heval2]
  omega

/-! ### Section 4: Kelly's degree-histogram recovery and core / mark invariants -/

def Graph.starSum {n : Nat} (G : Graph n) (k : Nat) : Nat :=
  finSum (fun u => choose (G.deg u) k)

theorem Iso.map_starSum {n : Nat} {G H : Graph n} (φ : Iso G H) (k : Nat) :
    H.starSum k = G.starSum k := by
  unfold Graph.starSum
  rw [← finSum_bij φ.toFun φ.invFun φ.left_inv φ.right_inv (fun v => choose (H.deg v) k)]
  apply finSum_congr; intro u; rw [φ.map_deg u]

/-- Kelly's exact star-count identity on the edge deck:
    `deckSum G (fun C => C.starSum k) = (G.edgeCount - k) * G.starSum k` for all `k ≤ G.edgeCount`. -/
theorem kelly_starSum {n : Nat} (G : Graph n) (k : Nat) (hk : k ≤ G.edgeCount) :
    deckSum G (fun C => C.starSum k) = (G.edgeCount - k) * G.starSum k := by
  -- Multiply both sides by 2 and use `deckDoubleSum`!
  have h2 : 2 * deckSum G (fun C => C.starSum k) = 2 * ((G.edgeCount - k) * G.starSum k) := by
    rw [← deckDoubleSum_eq_two_mul_deckSum]
    unfold deckDoubleSum Graph.starSum
    -- Swap outer (a, b) with inner u:
    have hswap :
        finSum (fun a => finSum (fun b =>
          if G.adj a b then finSum (fun u => choose ((G.delPair a b).deg u) k) else 0)) =
        finSum (fun u => finSum (fun a => finSum (fun b =>
          if G.adj a b then choose ((G.delPair a b).deg u) k else 0))) := by
      have h1 :
          finSum (fun a => finSum (fun b =>
            if G.adj a b then finSum (fun u => choose ((G.delPair a b).deg u) k) else 0)) =
          finSum (fun a => finSum (fun b => finSum (fun u =>
            if G.adj a b then choose ((G.delPair a b).deg u) k else 0))) := by
        apply finSum_congr; intro a; apply finSum_congr; intro b
        cases G.adj a b
        · simp [finSum_zero]
        · simp
      rw [h1]
      have h2' : ∀ a,
          finSum (fun b => finSum (fun u =>
            if G.adj a b then choose ((G.delPair a b).deg u) k else 0)) =
          finSum (fun u => finSum (fun b =>
            if G.adj a b then choose ((G.delPair a b).deg u) k else 0)) :=
        fun a => finSum_comm _
      rw [finSum_congr h2']
      exact finSum_comm _
    rw [hswap]
    -- Also note 2 * edgeCount = ∑ a ∑ b [adj a b]
    have h2m : 2 * G.edgeCount = finSum (fun a => finSum (fun b => if G.adj a b then 1 else 0)) := by
      have := deckDoubleSum_eq_two_mul_deckSum G (fun _ => 1)
      rw [← edgeCount_eq_deckSum_one] at this
      exact this.symm
    -- For each fixed vertex u, evaluate ∑ a ∑ b [adj a b] * choose ((G.delPair a b).deg u) k
    have hper_u : ∀ u : Fin n,
        finSum (fun a => finSum (fun b =>
          if G.adj a b then choose ((G.delPair a b).deg u) k else 0)) =
        2 * ((G.edgeCount - k) * choose (G.deg u) k) := by
      intro u
      have hinc : finSum (fun a => finSum (fun b =>
          if G.adj a b ∧ (u = a ∨ u = b) then 1 else 0)) = 2 * G.deg u := by
        have hsp :
            finSum (fun a => finSum (fun b => if G.adj a b ∧ (u = a ∨ u = b) then 1 else 0)) =
            finSum (fun a => finSum (fun b =>
              (if a = u ∧ G.adj a b then 1 else 0) + (if b = u ∧ G.adj a b then 1 else 0))) := by
          apply finSum_congr; intro a; apply finSum_congr; intro b
          cases hadj : G.adj a b
          · simp
          · have hne : a ≠ b := by intro h; subst h; rw [G.loopless] at hadj; cases hadj
            by_cases hua : u = a
            · subst hua
              have hub : b ≠ u := hne.symm
              simp [hub]
            · by_cases hub : u = b
              · subst hub
                have hua' : a ≠ u := fun h => hua h.symm
                simp [hua']
              · have h1' : a ≠ u := fun h => hua h.symm
                have h2' : b ≠ u := fun h => hub h.symm
                simp [hua, hub, h1', h2']
        rw [hsp]
        have hadd :
            finSum (fun a => finSum (fun b =>
              (if a = u ∧ G.adj a b then 1 else 0) + (if b = u ∧ G.adj a b then 1 else 0))) =
            finSum (fun a => finSum (fun b => if a = u ∧ G.adj a b then 1 else 0)) +
            finSum (fun a => finSum (fun b => if b = u ∧ G.adj a b then 1 else 0)) := by
          rw [← finSum_add]; apply finSum_congr; intro a; exact finSum_add _ _
        rw [hadd]
        have hp1 : finSum (fun a => finSum (fun b => if a = u ∧ G.adj a b then 1 else 0)) = G.deg u := by
          have hc : ∀ a, finSum (fun b => if a = u ∧ G.adj a b then 1 else 0) =
              if a = u then G.deg u else 0 := by
            intro a; by_cases ha : a = u
            · subst ha; simp [Graph.deg, finCount]
            · simp [ha, finSum_zero]
          rw [finSum_congr hc, finSum_single]
        have hp2 : finSum (fun a => finSum (fun b => if b = u ∧ G.adj a b then 1 else 0)) = G.deg u := by
          rw [finSum_comm]
          have hc : ∀ b, finSum (fun a => if b = u ∧ G.adj a b then 1 else 0) =
              if b = u then G.deg u else 0 := by
            intro b; by_cases hb : b = u
            · subst hb
              simp only [true_and, ↓reduceIte]
              unfold Graph.deg finCount
              apply finSum_congr; intro a; rw [G.symm a b]
            · simp [hb, finSum_zero]
          rw [finSum_congr hc, finSum_single]
        rw [hp1, hp2]; omega
      have hnon : finSum (fun a => finSum (fun b =>
          if G.adj a b ∧ ¬ (u = a ∨ u = b) then 1 else 0)) = 2 * (G.edgeCount - G.deg u) := by
        have htot :
            finSum (fun a => finSum (fun b => if G.adj a b ∧ (u = a ∨ u = b) then 1 else 0)) +
            finSum (fun a => finSum (fun b => if G.adj a b ∧ ¬ (u = a ∨ u = b) then 1 else 0)) =
            2 * G.edgeCount := by
          rw [h2m, ← finSum_add]
          apply finSum_congr; intro a; rw [← finSum_add]
          apply finSum_congr; intro b
          cases G.adj a b
          · simp
          · by_cases h : u = a ∨ u = b <;> simp [h]
        have hle := G.deg_le_edgeCount u
        omega
      -- Now split the sum for u into incident vs non-incident ordered edges
      have hsplit_u :
          finSum (fun a => finSum (fun b =>
            if G.adj a b then choose ((G.delPair a b).deg u) k else 0)) =
          choose (G.deg u - 1) k *
            finSum (fun a => finSum (fun b => if G.adj a b ∧ (u = a ∨ u = b) then 1 else 0)) +
          choose (G.deg u) k *
            finSum (fun a => finSum (fun b => if G.adj a b ∧ ¬ (u = a ∨ u = b) then 1 else 0)) := by
        rw [← finSum_mul_left, ← finSum_mul_left]
        have h1' :
            finSum (fun a => choose (G.deg u - 1) k *
              finSum (fun b => if G.adj a b ∧ (u = a ∨ u = b) then 1 else 0)) =
            finSum (fun a => finSum (fun b =>
              if G.adj a b ∧ (u = a ∨ u = b) then choose (G.deg u - 1) k else 0)) := by
          apply finSum_congr; intro a; rw [← finSum_mul_left]
          apply finSum_congr; intro b; by_cases h : G.adj a b ∧ (u = a ∨ u = b) <;> simp [h]
        have h2' :
            finSum (fun a => choose (G.deg u) k *
              finSum (fun b => if G.adj a b ∧ ¬ (u = a ∨ u = b) then 1 else 0)) =
            finSum (fun a => finSum (fun b =>
              if G.adj a b ∧ ¬ (u = a ∨ u = b) then choose (G.deg u) k else 0)) := by
          apply finSum_congr; intro a; rw [← finSum_mul_left]
          apply finSum_congr; intro b
          by_cases h : G.adj a b = true ∧ ¬ (u = a ∨ u = b)
          · simp [h]
          · simp only [h, ↓reduceIte, Nat.mul_zero]
        rw [h1', h2', ← finSum_add]
        apply finSum_congr; intro a; rw [← finSum_add]
        apply finSum_congr; intro b
        cases hadj : G.adj a b
        · simp
        · rw [G.deg_delPair hadj u]
          by_cases h : u = a ∨ u = b <;> simp [h]
      rw [hsplit_u, hinc, hnon]
      -- Algebra: choose(d-1,k)*(2*d) + choose(d,k)*(2*(m-d)) = 2*((m-k)*choose(d,k))
      have hd_le_m := G.deg_le_edgeCount u
      have hmul := mul_choose_pred (G.deg u) k
      by_cases hkd : k ≤ G.deg u
      · have hstep1 : choose (G.deg u - 1) k * (2 * G.deg u) =
            2 * ((G.deg u - k) * choose (G.deg u) k) := by
          calc choose (G.deg u - 1) k * (2 * G.deg u)
              = 2 * (G.deg u * choose (G.deg u - 1) k) := by
                rw [Nat.mul_comm (choose (G.deg u - 1) k), Nat.mul_assoc, Nat.mul_comm (G.deg u)]
            _ = 2 * ((G.deg u - k) * choose (G.deg u) k) := by rw [hmul]
        have hstep2 : choose (G.deg u) k * (2 * (G.edgeCount - G.deg u)) =
            2 * ((G.edgeCount - G.deg u) * choose (G.deg u) k) := by
          rw [Nat.mul_comm (choose (G.deg u) k), Nat.mul_assoc, Nat.mul_comm (G.edgeCount - G.deg u)]
        rw [hstep1, hstep2, ← Nat.mul_add, ← Nat.add_mul]
        have hadd_eq : (G.deg u - k) + (G.edgeCount - G.deg u) = G.edgeCount - k := by omega
        rw [hadd_eq]
      · have hz1 : choose (G.deg u) k = 0 := choose_gt (by omega)
        have hz2 : choose (G.deg u - 1) k = 0 := choose_gt (by omega)
        simp [hz1, hz2]
    rw [finSum_congr hper_u]
    calc finSum (fun u => 2 * ((G.edgeCount - k) * choose (G.deg u) k))
        = 2 * finSum (fun u => (G.edgeCount - k) * choose (G.deg u) k) := finSum_mul_left 2 _
      _ = 2 * ((G.edgeCount - k) * finSum (fun u => choose (G.deg u) k)) := by
          rw [finSum_mul_left]
  omega

/-- Express `starSum G k` in terms of `degCount G d` (summing `d` from `0` to `n`). -/
theorem starSum_eq_degCount_sum {n : Nat} (G : Graph n) (k : Nat) :
    G.starSum k = finSum (fun d : Fin (n + 1) => choose d.val k * G.degCount d.val) := by
  have hdeg_lt : ∀ u : Fin n, G.deg u < n + 1 := by
    intro u
    have hle : G.deg u ≤ finSum (fun _ : Fin n => 1) := by
      unfold Graph.deg finCount
      exact finSum_le_of_pointwise (fun v => by cases h : G.adj u v <;> simp [h])
    have hones : ∀ m : Nat, finSum (fun _ : Fin m => 1) = m := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => simp [finSum, ih]
    rw [hones n] at hle
    omega
  unfold Graph.starSum
  calc finSum (fun u : Fin n => choose (G.deg u) k)
      = finSum (fun u : Fin n => finSum (fun d : Fin (n + 1) =>
          if G.deg u = d.val then choose d.val k else 0)) := by
        apply finSum_congr; intro u
        let du : Fin (n + 1) := ⟨G.deg u, hdeg_lt u⟩
        have hcongr :
            finSum (fun d : Fin (n + 1) => if G.deg u = d.val then choose d.val k else 0) =
            finSum (fun d : Fin (n + 1) => if d = du then choose (G.deg u) k else 0) := by
          apply finSum_congr; intro d
          by_cases h : d = du
          · subst h; simp [du]
          · have hne : G.deg u ≠ d.val := fun he => h (Fin.ext he.symm)
            simp [h, hne]
        rw [hcongr, finSum_single]
    _ = finSum (fun d : Fin (n + 1) => finSum (fun u : Fin n =>
          if G.deg u = d.val then choose d.val k else 0)) := finSum_comm _
    _ = finSum (fun d : Fin (n + 1) => choose d.val k * G.degCount d.val) := by
        apply finSum_congr; intro d
        unfold Graph.degCount finCount
        rw [← finSum_mul_left]
        apply finSum_congr; intro u
        by_cases h : G.deg u = d.val <;> simp [h]

/-- Triangular back-substitution: equal `starSum` for all `k` implies equal `degCount` for all `d`. -/
theorem degCount_eq_of_starSum_eq {n : Nat} {G H : Graph n}
    (hstar : ∀ k : Nat, G.starSum k = H.starSum k) :
    ∀ d : Nat, G.degCount d = H.degCount d := by
  have hdeg_le : ∀ (X : Graph n) (u : Fin n), X.deg u ≤ n := by
    intro X u
    unfold Graph.deg finCount
    have hle : finSum (fun v : Fin n => if X.adj u v then 1 else 0) ≤ finSum (fun _ : Fin n => 1) :=
      finSum_le_of_pointwise (fun v => by cases X.adj u v <;> simp)
    have hones : ∀ m : Nat, finSum (fun _ : Fin m => 1) = m := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => simp [finSum, ih]
    rw [hones n] at hle; exact hle
  have hgt : ∀ d : Nat, n < d → G.degCount d = H.degCount d := by
    intro d hd
    have hz : ∀ X : Graph n, X.degCount d = 0 := by
      intro X; unfold Graph.degCount
      rw [finCount_eq_zero_iff]; intro u
      have := hdeg_le X u
      simp [show X.deg u ≠ d by omega]
    rw [hz G, hz H]
  -- Strong downward induction on `t = n - d` (i.e. prove for `d = n - t`)
  have hdown : ∀ t : Nat, t ≤ n → G.degCount (n - t) = H.degCount (n - t) := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro ht
      let k := n - t
      have hsk := hstar k
      rw [starSum_eq_degCount_sum G k, starSum_eq_degCount_sum H k] at hsk
      -- Every term with d.val ≠ k is either 0 (d.val < k) or equal by ih (d.val > k)
      let kf : Fin (n + 1) := ⟨k, by omega⟩
      have hupdG := finSum_update (fun d : Fin (n + 1) => choose d.val k * G.degCount d.val) kf 0
      have hupdH := finSum_update (fun d : Fin (n + 1) => choose d.val k * H.degCount d.val) kf 0
      have hrest :
          finSum (fun d : Fin (n + 1) => if d = kf then 0 else choose d.val k * G.degCount d.val) =
          finSum (fun d : Fin (n + 1) => if d = kf then 0 else choose d.val k * H.degCount d.val) := by
        apply finSum_congr; intro d
        by_cases hdk : d = kf
        · simp [hdk]
        · simp only [hdk, ↓reduceIte]
          have hne : d.val ≠ k := fun he => hdk (Fin.ext he)
          by_cases hlt : d.val < k
          · simp [choose_gt hlt]
          · have hgt_k : k < d.val := by omega
            have hd_eq : d.val = n - (n - d.val) := by omega
            have hlt_t : n - d.val < t := by omega
            have hle_n : n - d.val ≤ n := by omega
            have heq_dc := ih (n - d.val) hlt_t hle_n
            rw [← hd_eq] at heq_dc
            rw [heq_dc]
      have hck : choose kf.val k = 1 := choose_self k
      change finSum (fun d : Fin (n + 1) => if d = kf then 0 else choose d.val k * G.degCount d.val) +
          choose kf.val k * G.degCount kf.val =
          finSum (fun d : Fin (n + 1) => choose d.val k * G.degCount d.val) + 0 at hupdG
      change finSum (fun d : Fin (n + 1) => if d = kf then 0 else choose d.val k * H.degCount d.val) +
          choose kf.val k * H.degCount kf.val =
          finSum (fun d : Fin (n + 1) => choose d.val k * H.degCount d.val) + 0 at hupdH
      rw [hck, Nat.one_mul] at hupdG hupdH
      change G.degCount kf.val = H.degCount kf.val
      omega
  intro d
  by_cases hd : d ≤ n
  · have := hdown (n - d) (by omega)
    have heq : n - (n - d) = d := by omega
    rw [heq] at this; exact this
  · exact hgt d (by omega)

/-- Full Kelly degree-histogram recovery from `EdgeDeckEq G H` when neither graph has a universal star center. -/
theorem degCount_eq_of_edgeDeckEq {n : Nat} {G H : Graph n} (D : EdgeDeckEq G H)
    (hG : ∀ u, G.deg u < G.edgeCount) (hH : ∀ u, H.deg u < H.edgeCount) :
    ∀ d : Nat, G.degCount d = H.degCount d := by
  have hm : G.edgeCount = H.edgeCount := edgeCount_eq_of_edgeDeckEq D
  apply degCount_eq_of_starSum_eq
  intro k
  by_cases hk : k < G.edgeCount
  · have hsum := deckSum_eq_of_edgeDeckEq D (fun C => C.starSum k) (fun X Y φ => (φ.map_starSum k).symm)
    rw [kelly_starSum G k (by omega), kelly_starSum H k (by omega), ← hm] at hsum
    have hpos : 0 < G.edgeCount - k := by omega
    exact Nat.eq_of_mul_eq_mul_left hpos hsum
  · have hzG : G.starSum k = 0 := by
      unfold Graph.starSum; rw [finSum_eq_zero_iff]; intro u
      exact choose_gt (by have := hG u; omega)
    have hzH : H.starSum k = 0 := by
      unfold Graph.starSum; rw [finSum_eq_zero_iff]; intro u
      exact choose_gt (by have := hH u; omega)
    rw [hzG, hzH]

/-! ### Section 5: Hypothesis of `Ordinary.md` Prop. 1 and deck-invariant extraction -/

/-- A walk in `G - x` encoded as a nonempty list of vertices avoiding `x`,
    with consecutive vertices adjacent in `G`. -/
def IsCoreWalk {n : Nat} (G : Graph n) (x : Fin n) : List (Fin n) → Prop
  | [] => False
  | [u] => u ≠ x
  | u :: v :: rest => u ≠ x ∧ G.adj u v = true ∧ IsCoreWalk G x (v :: rest)

def walkEnds {n : Nat} : List (Fin n) → Option (Fin n × Fin n)
  | [] => none
  | [u] => some (u, u)
  | u :: rest =>
    match walkEnds rest with
    | none => none
    | some (_, w) => some (u, w)

/-- Exact hypotheses of Proposition 1 of `Ordinary.md` (isolated ordinary mark).
    Notice: NO independence of bivalent vertices and NO degree-gap condition are assumed. -/
structure HasIsolatedOrdinaryMark {n : Nat} (G : Graph n) (x v : Fin n) (r : Nat) : Prop where
  hr : 3 ≤ r
  x_deg : G.deg x = 1
  xv_adj : G.adj x v = true
  v_deg : G.deg v = r + 1
  core_min_deg : ∀ u : Fin n, u ≠ x → 2 ≤ G.deg u
  mark_nbrs_biv : ∀ a : Fin n, a ≠ x → G.adj v a = true → G.deg a = 2
  core_conn : ∀ u w : Fin n, u ≠ x → w ≠ x →
    ∃ p : List (Fin n), IsCoreWalk G x p ∧ walkEnds p = some (u, w)

/-- Helper: unique neighbor of a degree-1 vertex. -/
theorem deg_eq_one_unique_nbr {n : Nat} (G : Graph n) {u a b : Fin n}
    (hdeg : G.deg u = 1) (ha : G.adj u a = true) (hb : G.adj u b = true) : a = b :=
  finCount_eq_one_unique (fun w => G.adj u w) hdeg ha hb

theorem deg_pos_exists_nbr {n : Nat} (G : Graph n) {u : Fin n} (hpos : 0 < G.deg u) :
    ∃ a : Fin n, G.adj u a = true :=
  (finCount_pos_iff (fun w => G.adj u w)).mp hpos

theorem deg_ge_two_exists_other_nbr {n : Nat} (G : Graph n) {u a : Fin n}
    (h2 : 2 ≤ G.deg u) : ∃ b : Fin n, b ≠ a ∧ G.adj u b = true :=
  finCount_ge_two_exists_other (fun w => G.adj u w) h2 a

/-- Helper: `G.degCount d = 0 ↔ ∀ u, G.deg u ≠ d`. -/
theorem degCount_eq_zero_iff {n : Nat} (G : Graph n) (d : Nat) :
    G.degCount d = 0 ↔ ∀ u : Fin n, G.deg u ≠ d := by
  unfold Graph.degCount
  rw [finCount_eq_zero_iff]
  constructor
  · intro h u heq
    have hu := h u
    simp [heq] at hu
  · intro h u
    have hne := h u
    simp [hne]

theorem degCount_eq_one_iff {n : Nat} (G : Graph n) (d : Nat) :
    G.degCount d = 1 ↔ ∃ x : Fin n, G.deg x = d ∧ ∀ u : Fin n, G.deg u = d → u = x := by
  constructor
  · intro h1
    have hpos : 0 < G.degCount d := by omega
    obtain ⟨x, hx⟩ := (finCount_pos_iff _).mp hpos
    have hxd : G.deg x = d := of_decide_eq_true hx
    refine ⟨x, hxd, fun u hu => ?_⟩
    exact finCount_eq_one_unique (fun w => decide (G.deg w = d)) h1 (decide_eq_true hu) hx
  · rintro ⟨x, hxd, huniq⟩
    unfold Graph.degCount finCount
    have hcongr :
        finSum (fun i : Fin n => if decide (G.deg i = d) = true then 1 else 0) =
        finSum (fun i : Fin n => if i = x then 1 else 0) := by
      apply finSum_congr; intro i
      by_cases hi : i = x
      · subst hi; simp [hxd]
      · have hne : G.deg i ≠ d := fun he => hi (huniq i he)
        simp [hi, hne]
    rw [hcongr, finSum_single]

/-- Sum of squared degrees `∑ u, deg(u)^2` (used for one-line mark-degree recovery). -/
def Graph.sqDegSum {n : Nat} (G : Graph n) : Nat :=
  finSum (fun u => G.deg u * G.deg u)

theorem Iso.map_sqDegSum {n : Nat} {G H : Graph n} (φ : Iso G H) :
    H.sqDegSum = G.sqDegSum := by
  unfold Graph.sqDegSum
  rw [← finSum_bij φ.toFun φ.invFun φ.left_inv φ.right_inv (fun v => H.deg v * H.deg v)]
  apply finSum_congr; intro u; rw [φ.map_deg u]

theorem sqDegSum_eq_of_degCount_eq {n : Nat} {G H : Graph n}
    (hdc : ∀ d, G.degCount d = H.degCount d) : G.sqDegSum = H.sqDegSum := by
  have hrep : ∀ X : Graph n,
      X.sqDegSum = finSum (fun d : Fin (n + 1) => d.val * d.val * X.degCount d.val) := by
    intro X
    have hdeg_lt : ∀ u : Fin n, X.deg u < n + 1 := by
      intro u
      have hle : X.deg u ≤ finSum (fun _ : Fin n => 1) := by
        unfold Graph.deg finCount
        exact finSum_le_of_pointwise (fun v => by cases h : X.adj u v <;> simp [h])
      have hones : ∀ m : Nat, finSum (fun _ : Fin m => 1) = m := by
        intro m; induction m with
        | zero => rfl
        | succ m ih => simp [finSum, ih]
      rw [hones n] at hle; omega
    unfold Graph.sqDegSum
    calc finSum (fun u : Fin n => X.deg u * X.deg u)
        = finSum (fun u : Fin n => finSum (fun d : Fin (n + 1) =>
            if X.deg u = d.val then d.val * d.val else 0)) := by
          apply finSum_congr; intro u
          let du : Fin (n + 1) := ⟨X.deg u, hdeg_lt u⟩
          have hc :
              finSum (fun d : Fin (n + 1) => if X.deg u = d.val then d.val * d.val else 0) =
              finSum (fun d : Fin (n + 1) => if d = du then X.deg u * X.deg u else 0) := by
            apply finSum_congr; intro d
            by_cases h : d = du
            · subst h; simp [du]
            · have hne : X.deg u ≠ d.val := fun he => h (Fin.ext he.symm)
              simp [h, hne]
          rw [hc, finSum_single]
      _ = finSum (fun d : Fin (n + 1) => finSum (fun u : Fin n =>
            if X.deg u = d.val then d.val * d.val else 0)) := finSum_comm _
      _ = finSum (fun d : Fin (n + 1) => d.val * d.val * X.degCount d.val) := by
          apply finSum_congr; intro d
          unfold Graph.degCount finCount
          rw [← finSum_mul_left]
          apply finSum_congr; intro u
          by_cases h : X.deg u = d.val <;> simp [h]
  rw [hrep G, hrep H]
  apply finSum_congr; intro d; rw [hdc d.val]

theorem sqDegSum_delLeaf {n : Nat} (X : Graph n) {x v : Fin n}
    (hx : X.deg x = 1) (hadj : X.adj x v = true) :
    X.sqDegSum = (X.delPair x v).sqDegSum + 2 * X.deg v := by
  have hxv : x ≠ v := by intro h; subst h; rw [X.loopless] at hadj; cases hadj
  have hv_pos : 1 ≤ X.deg v := by
    have hpos : 0 < X.deg v := (finCount_pos_iff _).mpr ⟨x, by rw [X.symm]; exact hadj⟩
    omega
  -- Compare pointwise using finSum_update twice (at x and at v)!
  let f : Fin n → Nat := fun u => X.deg u * X.deg u
  let g : Fin n → Nat := fun u => (X.delPair x v).deg u * (X.delPair x v).deg u
  have hg_x : g x = 0 := by
    dsimp only [g]; rw [X.deg_delPair hadj x]; simp [hx]
  have hg_v : g v = (X.deg v - 1) * (X.deg v - 1) := by
    dsimp only [g]; rw [X.deg_delPair hadj v]; simp
  have hother : ∀ u, u ≠ x → u ≠ v → g u = f u := by
    intro u hux huv
    dsimp only [f, g]; rw [X.deg_delPair hadj u]
    have hnot : ¬ (u = x ∨ u = v) := by rintro (h | h); exact hux h; exact huv h
    simp [hnot]
  -- Rewrite g as updating f at x to 0, then at v to (deg v - 1)^2
  let f1 : Fin n → Nat := fun u => if u = x then 0 else f u
  have h1 := finSum_update f x 0
  have h2 := finSum_update f1 v ((X.deg v - 1) * (X.deg v - 1))
  have hf1_v : f1 v = f v := by dsimp only [f1]; rw [ite_eq_right hxv.symm]
  have hcongr : finSum (fun u => if u = v then (X.deg v - 1) * (X.deg v - 1) else f1 u) = finSum g := by
    apply finSum_congr; intro u
    by_cases huv : u = v
    · subst huv; simp [hg_v]
    · rw [ite_eq_right huv]
      dsimp only [f1]
      by_cases hux : u = x
      · subst hux; simp [hg_x]
      · rw [ite_eq_right hux]; exact (hother u hux huv).symm
  rw [hcongr, hf1_v] at h2
  have hfx : f x = 1 := by dsimp only [f]; rw [hx]
  have hsq : X.deg v * X.deg v = (X.deg v - 1) * (X.deg v - 1) + 2 * X.deg v - 1 := by
    cases hd : X.deg v with
    | zero => omega
    | succ d =>
      have h1 : (d + 1) * (d + 1) = d * d + 2 * d + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      have h2 : (d + 1 - 1) * (d + 1 - 1) = d * d := rfl
      omega
  change finSum f = finSum g + 2 * X.deg v
  change finSum f1 + f x = finSum f + 0 at h1
  change finSum g + f v = finSum f1 + (X.deg v - 1) * (X.deg v - 1) at h2
  have hfv : f v = X.deg v * X.deg v := rfl
  omega

/-- Special card detector (isomorphism invariant): no isolate, unique leaf, leaf's neighbor has degree `r`. -/
def isSpecialCard {n : Nat} (X : Graph n) (r : Nat) : Nat :=
  if X.degCount 0 = 0 ∧ X.degCount 1 = 1 ∧
     0 < finCount (fun u => decide (X.deg u = 1) &&
           decide (0 < finCount (fun w => X.adj u w && decide (X.deg w = r))))
  then 1 else 0

theorem isSpecialCard_iso {n : Nat} {X Y : Graph n} (φ : Iso X Y) (r : Nat) :
    isSpecialCard X r = isSpecialCard Y r := by
  have hcount :
      finCount (fun u => decide (Y.deg u = 1) &&
        decide (0 < finCount (fun w => Y.adj u w && decide (Y.deg w = r)))) =
      finCount (fun u => decide (X.deg u = 1) &&
        decide (0 < finCount (fun w => X.adj u w && decide (X.deg w = r)))) := by
    have hinner : ∀ u : Fin n,
        finCount (fun w => Y.adj (φ.toFun u) w && decide (Y.deg w = r)) =
        finCount (fun w => X.adj u w && decide (X.deg w = r)) := by
      intro u
      unfold finCount
      rw [← finSum_bij φ.toFun φ.invFun φ.left_inv φ.right_inv]
      apply finSum_congr; intro w
      simp only [φ.map_adj u w, φ.map_deg w]
    change finSum (fun u => if (decide (Y.deg u = 1) &&
        decide (0 < finCount (fun w => Y.adj u w && decide (Y.deg w = r)))) = true then 1 else 0) =
      finSum (fun u => if (decide (X.deg u = 1) &&
        decide (0 < finCount (fun w => X.adj u w && decide (X.deg w = r)))) = true then 1 else 0)
    rw [← finSum_bij φ.toFun φ.invFun φ.left_inv φ.right_inv]
    apply finSum_congr; intro u
    simp only [φ.map_deg u, hinner u]
  unfold isSpecialCard
  rw [φ.map_degCount 0, φ.map_degCount 1, hcount]

/-- Core shared properties of ANY rival state `X` (`Iso X G ∨ Iso X H`). -/
structure RivalProps {n : Nat} (G : Graph n) (x v : Fin n) (r : Nat) (X : Graph n) : Type where
  degCount_eq : ∀ d, X.degCount d = G.degCount d
  xX : Fin n
  vX : Fin n
  xX_deg : X.deg xX = 1
  xX_unique : ∀ u, X.deg u = 1 → u = xX
  no_iso : ∀ u, 1 ≤ X.deg u
  xXvX_adj : X.adj xX vX = true
  vX_deg : X.deg vX = r + 1
  core_iso : Nonempty (Iso (X.delPair xX vX) (G.delPair x v))
  mark_nbrs_biv : ∀ a : Fin n, a ≠ xX → X.adj vX a = true → X.deg a = 2

def rivalProps_of_iso {n : Nat} {G X Y : Graph n} {x v : Fin n} {r : Nat}
    (hX : RivalProps G x v r X) (φ : Iso X Y) : RivalProps G x v r Y where
  degCount_eq d := by rw [φ.map_degCount d, hX.degCount_eq d]
  xX := φ.toFun hX.xX
  vX := φ.toFun hX.vX
  xX_deg := by rw [φ.map_deg, hX.xX_deg]
  xX_unique u hu := by
    have h1 : X.deg (φ.invFun u) = 1 := by
      have := φ.map_deg (φ.invFun u); rw [φ.right_inv u] at this; omega
    have heq := hX.xX_unique (φ.invFun u) h1
    rw [← φ.right_inv u, heq]
  no_iso u := by
    have := φ.map_deg (φ.invFun u); rw [φ.right_inv u] at this
    have := hX.no_iso (φ.invFun u); omega
  xXvX_adj := by rw [φ.map_adj, hX.xXvX_adj]
  vX_deg := by rw [φ.map_deg, hX.vX_deg]
  core_iso := by
    obtain ⟨ψ⟩ := hX.core_iso
    exact ⟨(φ.map_delPair hX.xX hX.vX).symm.trans ψ⟩
  mark_nbrs_biv a hne hadj := by
    let a0 := φ.invFun a
    have ha0_ne : a0 ≠ hX.xX := by
      intro he; apply hne; rw [← φ.right_inv a]; exact congrArg φ.toFun he
    have ha0_adj : X.adj hX.vX a0 = true := by
      have := φ.map_adj hX.vX a0; rw [φ.right_inv a] at this; rw [← this]; exact hadj
    have hdeg := hX.mark_nbrs_biv a0 ha0_ne ha0_adj
    have := φ.map_deg a0; rw [φ.right_inv a] at this; omega

def rivalProps_self {n : Nat} {G : Graph n} {x v : Fin n} {r : Nat}
    (hG : HasIsolatedOrdinaryMark G x v r) : RivalProps G x v r G where
  degCount_eq _ := rfl
  xX := x
  vX := v
  xX_deg := hG.x_deg
  xX_unique u hu := by
    by_cases hux : u = x
    · exact hux
    · have := hG.core_min_deg u hux; omega
  no_iso u := by
    by_cases hux : u = x
    · subst hux; rw [hG.x_deg]; exact Nat.le_refl 1
    · have := hG.core_min_deg u hux; omega
  xXvX_adj := hG.xv_adj
  vX_deg := hG.v_deg
  core_iso := ⟨Iso.refl _⟩
  mark_nbrs_biv := hG.mark_nbrs_biv

/-- Deck invariant extraction: if `G` satisfies `HasIsolatedOrdinaryMark G x v r` and `EdgeDeckEq G H`,
    then `H` also satisfies `RivalProps G x v r H`! -/
theorem rivalProps_of_edgeDeckEq {n : Nat} {G H : Graph n} {x v : Fin n} {r : Nat}
    (hG : HasIsolatedOrdinaryMark G x v r) (D : EdgeDeckEq G H) :
    Nonempty (RivalProps G x v r H) := by
  have hxv : x ≠ v := by intro h; have h1 := hG.xv_adj; rw [h, G.loopless] at h1; cases h1
  -- 1. Pick a core neighbor `a0` of `v` in `G` and its other neighbor `s0`
  have hv_ge2 : 2 ≤ G.deg v := by have := hG.hr; have := hG.v_deg; omega
  obtain ⟨a0, ha0_ne, hva0⟩ := deg_ge_two_exists_other_nbr G (u := v) (a := x) hv_ge2
  have ha0_deg : G.deg a0 = 2 := hG.mark_nbrs_biv a0 ha0_ne hva0
  obtain ⟨s0, hs0_ne, ha0s0⟩ := deg_ge_two_exists_other_nbr G (u := a0) (a := v) (by omega)
  -- 2. Show `∀ u, G.deg u < G.edgeCount`
  have hG_lt : ∀ u : Fin n, G.deg u < G.edgeCount := by
    intro u
    by_cases huv : u = v
    · subst huv
      have ha0_nev : a0 ≠ u := by intro h; subst h; rw [G.loopless] at hva0; cases hva0
      exact deg_lt_edgeCount_of_missed_edge G u a0 s0 ha0s0 ha0_nev hs0_ne
    · obtain ⟨b, hbu, hvb⟩ := deg_ge_two_exists_other_nbr G (u := v) (a := u) hv_ge2
      exact deg_lt_edgeCount_of_missed_edge G u v b hvb (fun h => huv h.symm) hbu
  -- 3. Card `G.delPair v a0` has NO isolates, so `H` has an isolate-free card, hence `∀ u, H.deg u < H.edgeCount`
  have hva0_ne : v ≠ a0 := by intro h; subst h; rw [G.loopless] at hva0; cases hva0
  have hGcard_noiso : (G.delPair v a0).degCount 0 = 0 := by
    rw [degCount_eq_zero_iff]; intro u
    rw [G.deg_delPair hva0 u]
    by_cases h : u = v ∨ u = a0
    · simp only [h, ↓reduceIte]
      rcases h with rfl | rfl
      · have := hG.v_deg; have := hG.hr; omega
      · omega
    · simp only [h, ↓reduceIte]
      by_cases hux : u = x
      · subst hux; rw [hG.x_deg]; omega
      · have := hG.core_min_deg u hux; omega
  let e_va0 : { e : Edge n // G.hasEdge e = true } :=
    ⟨mkEdge v a0 hva0_ne, by rw [G.hasEdge_mkEdge]; exact hva0⟩
  let f0 := D.bij e_va0
  obtain ⟨φ0⟩ := D.card_iso e_va0
  have hHcard_noiso : (H.delPair f0.val.val.1 f0.val.val.2).degCount 0 = 0 := by
    have h1 := φ0.map_degCount 0
    change (H.delEdge f0.val).degCount 0 = (G.delEdge e_va0.val).degCount 0 at h1
    rw [G.delEdge_mkEdge] at h1
    change (H.delPair f0.val.val.1 f0.val.val.2).degCount 0 = (G.delPair v a0).degCount 0 at h1
    rw [h1, hGcard_noiso]
  have hH_lt : ∀ u : Fin n, H.deg u < H.edgeCount := by
    intro u
    by_cases hex : ∃ a b : Fin n, H.adj a b = true ∧ a ≠ u ∧ b ≠ u
    · obtain ⟨a, b, hab, hau, hbu⟩ := hex
      exact deg_lt_edgeCount_of_missed_edge H u a b hab hau hbu
    · -- Every edge of H meets u! Look at f0 = (c, d): one endpoint is u, the other has H-deg = 1!
      let c := f0.val.val.1
      let d := f0.val.val.2
      have hcd_adj : H.adj c d = true := f0.property
      have hcd_ne : c ≠ d := by intro h; rw [h, H.loopless] at hcd_adj; cases hcd_adj
      have hcu_or_du : c = u ∨ d = u := by
        by_cases hcu : c = u
        · exact Or.inl hcu
        · by_cases hdu : d = u
          · exact Or.inr hdu
          · exact False.elim (hex ⟨c, d, hcd_adj, hcu, hdu⟩)
      -- Whichever endpoint w ∈ {c, d} differs from u has ONLY u as neighbor, so H.deg w = 1 -> isolate in H - cd!
      have hcontra : ∀ w : Fin n, (w = c ∨ w = d) → w ≠ u → False := by
        intro w hw hwu
        have hdeg1 : H.deg w ≤ 1 := by
          unfold Graph.deg finCount
          have hle : finSum (fun z => if H.adj w z = true then 1 else 0) ≤
              finSum (fun z => if z = u then 1 else 0) := by
            apply finSum_le_of_pointwise; intro z
            by_cases hzu : z = u
            · subst hzu; cases H.adj w z <;> simp
            · cases hadjz : H.adj w z
              · simp
              · exact False.elim (hex ⟨w, z, hadjz, hwu, hzu⟩)
          rw [finSum_single] at hle; exact hle
        have hcard0 := (degCount_eq_zero_iff _ 0).mp hHcard_noiso w
        rw [H.deg_delPair hcd_adj w] at hcard0
        simp only [hw, ↓reduceIte] at hcard0
        omega
      rcases hcu_or_du with rfl | rfl
      · exact False.elim (hcontra d (Or.inr rfl) hcd_ne.symm)
      · exact False.elim (hcontra c (Or.inl rfl) hcd_ne)
  -- 4. Kelly degree-histogram equality!
  have hdc : ∀ d, H.degCount d = G.degCount d := fun d => (degCount_eq_of_edgeDeckEq D hG_lt hH_lt d).symm
  -- 5. No isolates & unique leaf in H
  have hG_noiso_cnt : G.degCount 0 = 0 := by
    rw [degCount_eq_zero_iff]; intro u
    by_cases hux : u = x
    · subst hux; rw [hG.x_deg]; omega
    · have := hG.core_min_deg u hux; omega
  have hH_noiso : ∀ u, 1 ≤ H.deg u := by
    have h0 := (degCount_eq_zero_iff H 0).mp (by rw [hdc 0, hG_noiso_cnt])
    intro u; have := h0 u; omega
  have hG_leaf_cnt : G.degCount 1 = 1 := by
    rw [degCount_eq_one_iff]
    refine ⟨x, hG.x_deg, fun u hu => ?_⟩
    by_cases hux : u = x
    · exact hux
    · have := hG.core_min_deg u hux; omega
  obtain ⟨xH, hxH_deg, hxH_uniq⟩ := (degCount_eq_one_iff H 1).mp (by rw [hdc 1, hG_leaf_cnt])
  obtain ⟨vH, hxHvH_adj⟩ := deg_pos_exists_nbr H (u := xH) (by omega)
  -- 6. Sole isolate card gives `Iso (H - xH vH) (G - x v)`!
  have hxHvH_ne : xH ≠ vH := by intro h; subst h; rw [H.loopless] at hxHvH_adj; cases hxHvH_adj
  let e_xv : { e : Edge n // G.hasEdge e = true } :=
    ⟨mkEdge x v hxv, by rw [G.hasEdge_mkEdge]; exact hG.xv_adj⟩
  let f_iso := D.bij e_xv
  obtain ⟨φ_iso⟩ := D.card_iso e_xv
  have hG_iso_card : (G.delPair x v).degCount 0 = 1 := by
    rw [degCount_eq_one_iff]
    refine ⟨x, ?_, fun u hu => ?_⟩
    · rw [G.deg_delPair hG.xv_adj x]; simp [hG.x_deg]
    · rw [G.deg_delPair hG.xv_adj u] at hu
      by_cases hux : u = x
      · exact hux
      · by_cases huv : u = v
        · subst huv; simp only [or_true, ↓reduceIte] at hu; have := hG.v_deg; have := hG.hr; omega
        · have hnot : ¬ (u = x ∨ u = v) := by rintro (h | h); exact hux h; exact huv h
          simp only [hnot, ↓reduceIte] at hu
          have := hG.core_min_deg u hux; omega
  have hH_iso_card : (H.delPair f_iso.val.val.1 f_iso.val.val.2).degCount 0 = 1 := by
    have h1 := φ_iso.map_degCount 0
    change (H.delPair f_iso.val.val.1 f_iso.val.val.2).degCount 0 = (G.delEdge e_xv.val).degCount 0 at h1
    rw [G.delEdge_mkEdge] at h1; rw [h1, hG_iso_card]
  have hf_is_leaf : (f_iso.val.val.1 = xH ∧ f_iso.val.val.2 = vH) ∨
      (f_iso.val.val.1 = vH ∧ f_iso.val.val.2 = xH) := by
    obtain ⟨z, hz0, _⟩ := (degCount_eq_one_iff _ 0).mp hH_iso_card
    have hf_adj : H.adj f_iso.val.val.1 f_iso.val.val.2 = true := f_iso.property
    rw [H.deg_delPair hf_adj z] at hz0
    by_cases hzf : z = f_iso.val.val.1 ∨ z = f_iso.val.val.2
    · simp only [hzf, ↓reduceIte] at hz0
      have hz1 : H.deg z = 1 := by have := hH_noiso z; omega
      have hzxH : z = xH := hxH_uniq z hz1
      subst hzxH
      rcases hzf with h1 | h2
      · left; refine ⟨h1.symm, ?_⟩
        rw [← h1] at hf_adj
        exact (deg_eq_one_unique_nbr H hxH_deg hxHvH_adj hf_adj).symm
      · right; refine ⟨?_, h2.symm⟩
        rw [← h2, H.symm] at hf_adj
        exact (deg_eq_one_unique_nbr H hxH_deg hxHvH_adj hf_adj).symm
    · simp only [hzf, ↓reduceIte] at hz0
      have := hH_noiso z; omega
  have hcore_iso : Nonempty (Iso (H.delPair xH vH) (G.delPair x v)) := by
    have hcard_eq : H.delPair f_iso.val.val.1 f_iso.val.val.2 = H.delPair xH vH := by
      rcases hf_is_leaf with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, H.delPair_comm]
    have hG_eq : G.delEdge e_xv.val = G.delPair x v := G.delEdge_mkEdge x v hxv
    change Iso (G.delEdge e_xv.val) (H.delPair f_iso.val.val.1 f_iso.val.val.2) at φ_iso
    rw [hG_eq, hcard_eq] at φ_iso
    exact ⟨φ_iso.symm⟩
  -- 7. Mark degree recovery via `sqDegSum`!
  have hvH_deg : H.deg vH = r + 1 := by
    have hsq_eq : H.sqDegSum = G.sqDegSum := sqDegSum_eq_of_degCount_eq hdc
    obtain ⟨ψ⟩ := hcore_iso
    have hcore_sq : (G.delPair x v).sqDegSum = (H.delPair xH vH).sqDegSum := ψ.map_sqDegSum
    have hGsq := sqDegSum_delLeaf G hG.x_deg hG.xv_adj
    have hHsq := sqDegSum_delLeaf H hxH_deg hxHvH_adj
    have := hG.v_deg
    omega
  -- 8. Special card count gives `mark_nbrs_biv` for H!
  have hG_spec0 : deckSum G (fun C => isSpecialCard C r) = 0 := by
    unfold deckSum
    rw [finSum_eq_zero_iff]; intro a
    rw [finSum_eq_zero_iff]; intro b
    by_cases hab : (decide (a.val < b.val) && G.adj a b) = true
    · rw [ite_eq_left hab]
      have hadj : G.adj a b = true := by
        cases h1 : decide (a.val < b.val) <;> cases h2 : G.adj a b <;> simp [h1, h2] at hab ⊢
      unfold isSpecialCard
      by_cases hcond : (G.delPair a b).degCount 0 = 0 ∧ (G.delPair a b).degCount 1 = 1 ∧
          0 < finCount (fun u => decide ((G.delPair a b).deg u = 1) &&
                decide (0 < finCount (fun w => (G.delPair a b).adj u w && decide ((G.delPair a b).deg w = r))))
      · exfalso
        rcases hcond with ⟨h0, h1, hpos⟩
        obtain ⟨u, hu⟩ := (finCount_pos_iff _).mp hpos
        have hu1 : (G.delPair a b).deg u = 1 := by
          cases hA : decide ((G.delPair a b).deg u = 1)
          · simp [hA] at hu
          · exact of_decide_eq_true hA
        have hposw : 0 < finCount (fun w => (G.delPair a b).adj u w && decide ((G.delPair a b).deg w = r)) := by
          cases hA : decide ((G.delPair a b).deg u = 1)
          · simp [hA] at hu
          · simp [hA] at hu; exact hu
        obtain ⟨w, hw⟩ := (finCount_pos_iff _).mp hposw
        have huw : (G.delPair a b).adj u w = true := by
          cases hA : (G.delPair a b).adj u w <;> simp [hA] at hw ⊢
        have hwr : (G.delPair a b).deg w = r := by
          cases hA : (G.delPair a b).adj u w
          · simp [hA] at hw
          · simp [hA] at hw; exact hw
        -- First check x ≠ a ∧ x ≠ b (otherwise x has degree 0 -> contradicts h0!)
        have hx_not : ¬ (x = a ∨ x = b) := by
          intro hxab
          have hx0 := (degCount_eq_zero_iff _ 0).mp h0 x
          rw [G.deg_delPair hadj x, ite_eq_left hxab, hG.x_deg] at hx0
          omega
        -- Therefore x STILL has degree 1 in G.delPair a b, so u = x by uniqueness h1!
        have hx1 : (G.delPair a b).deg x = 1 := by
          rw [G.deg_delPair hadj x, ite_eq_right hx_not, hG.x_deg]
        obtain ⟨lf, _, hlf_uniq⟩ := (degCount_eq_one_iff _ 1).mp h1
        have hux : u = x := (hlf_uniq u hu1).trans (hlf_uniq x hx1).symm
        subst u
        -- Thus w must be v (the unique neighbor of x)!
        have hxv_card : (G.delPair a b).adj x v = true := by
          simp only [Graph.delPair]
          have hnot : ¬ ((x = a ∧ v = b) ∨ (x = b ∧ v = a)) := by
            rintro (⟨h1', _⟩ | ⟨h1', _⟩)
            · exact hx_not (Or.inl h1')
            · exact hx_not (Or.inr h1')
          rw [ite_eq_right hnot]; exact hG.xv_adj
        have hwv : w = v := deg_eq_one_unique_nbr (G.delPair a b) hu1 huw hxv_card
        subst w
        -- Since `(G.delPair a b).deg v = r < r + 1 = G.deg v`, edge ab MUST touch v!
        rw [G.deg_delPair hadj v] at hwr
        have hvab : v = a ∨ v = b := by
          by_cases hv : v = a ∨ v = b
          · exact hv
          · rw [ite_eq_right hv, hG.v_deg] at hwr; omega
        -- Let c be the OTHER endpoint of ab (c ≠ v, c ≠ x, G.adj v c = true -> G.deg c = 2 -> card deg 1!)
        have hc_ex : ∃ c : Fin n, (c = a ∨ c = b) ∧ c ≠ x ∧ G.adj v c = true := by
          rcases hvab with rfl | rfl
          · refine ⟨b, Or.inr rfl, fun h => hx_not (Or.inr h.symm), hadj⟩
          · refine ⟨a, Or.inl rfl, fun h => hx_not (Or.inl h.symm), by rw [G.symm]; exact hadj⟩
        obtain ⟨c, hcab, hcx, hvc⟩ := hc_ex
        have hc2 : G.deg c = 2 := hG.mark_nbrs_biv c hcx hvc
        have hc1 : (G.delPair a b).deg c = 1 := by
          rw [G.deg_delPair hadj c, ite_eq_left hcab, hc2]
        have hcx_eq : c = x := (hlf_uniq c hc1).trans (hlf_uniq x hx1).symm
        exact hcx hcx_eq
      · exact ite_eq_right hcond
    · rw [ite_eq_right hab]
  have hH_spec0 : deckSum H (fun C => isSpecialCard C r) = 0 := by
    rw [← deckSum_eq_of_edgeDeckEq D (fun C => isSpecialCard C r) (fun X Y φ => isSpecialCard_iso φ r)]
    exact hG_spec0
  have hH_biv : ∀ a : Fin n, a ≠ xH → H.adj vH a = true → H.deg a = 2 := by
    intro a haxH hvHa
    have ha_ge2 : 2 ≤ H.deg a := by
      have h1 := hH_noiso a
      have hne1 : H.deg a ≠ 1 := fun he => haxH (hxH_uniq a he)
      omega
    by_cases ha2 : H.deg a = 2
    · exact ha2
    · -- If H.deg a ≥ 3, then `H.delPair vH a` IS a special card, contradicting hH_spec0 = 0!
      exfalso
      have hvHa_ne : vH ≠ a := by intro h; subst h; rw [H.loopless] at hvHa; cases hvHa
      let e := mkEdge vH a hvHa_ne
      have he_lt : e.val.1.val < e.val.2.val := e.property
      have he_adj : H.adj e.val.1 e.val.2 = true := by
        have := H.hasEdge_mkEdge vH a hvHa_ne; unfold Graph.hasEdge at this; rw [this]; exact hvHa
      have he_del : H.delPair e.val.1 e.val.2 = H.delPair vH a := G.delEdge_mkEdge vH a hvHa_ne |> fun _ =>
        H.delEdge_mkEdge vH a hvHa_ne
      unfold deckSum at hH_spec0
      have h0e := (finSum_eq_zero_iff _).mp ((finSum_eq_zero_iff _).mp hH_spec0 e.val.1) e.val.2
      simp only [he_lt, he_adj, decide_true, Bool.and_self, ↓reduceIte, he_del] at h0e
      have hspec1 : isSpecialCard (H.delPair vH a) r = 1 := by
        unfold isSpecialCard
        apply ite_eq_left
        refine ⟨?_, ?_, ?_⟩
        · rw [degCount_eq_zero_iff]; intro u
          rw [H.deg_delPair hvHa u]
          by_cases hu : u = vH ∨ u = a
          · rw [ite_eq_left hu]
            rcases hu with rfl | rfl
            · have := hG.hr; omega
            · omega
          · rw [ite_eq_right hu]; have := hH_noiso u; omega
        · rw [degCount_eq_one_iff]
          refine ⟨xH, ?_, fun u hu => ?_⟩
          · rw [H.deg_delPair hvHa xH]
            have hnot : ¬ (xH = vH ∨ xH = a) := by
              rintro (h | h); exact hxHvH_ne h; exact haxH h.symm
            rw [ite_eq_right hnot, hxH_deg]
          · rw [H.deg_delPair hvHa u] at hu
            by_cases hu' : u = vH ∨ u = a
            · rw [ite_eq_left hu'] at hu
              rcases hu' with rfl | rfl
              · have := hG.hr; omega
              · omega
            · rw [ite_eq_right hu'] at hu
              exact hxH_uniq u hu
        · rw [finCount_pos_iff]
          refine ⟨xH, ?_⟩
          have hxH_c1 : (H.delPair vH a).deg xH = 1 := by
            rw [H.deg_delPair hvHa xH]
            have hnot : ¬ (xH = vH ∨ xH = a) := by
              rintro (h | h); exact hxHvH_ne h; exact haxH h.symm
            rw [ite_eq_right hnot, hxH_deg]
          have hvH_cr : (H.delPair vH a).deg vH = r := by
            rw [H.deg_delPair hvHa vH]; simp [hvH_deg]
          have hxHvH_c : (H.delPair vH a).adj xH vH = true := by
            dsimp only [Graph.delPair]
            have hnot : ¬ ((xH = vH ∧ vH = a) ∨ (xH = a ∧ vH = vH)) := by
              rintro (⟨h1', _⟩ | ⟨h1', _⟩); exact hxHvH_ne h1'; exact haxH h1'.symm
            rw [ite_eq_right hnot]; exact hxHvH_adj
          have hpos_vH : 0 < finCount (fun w => (H.delPair vH a).adj xH w && decide ((H.delPair vH a).deg w = r)) := by
            rw [finCount_pos_iff]
            exact ⟨vH, by simp [hxHvH_c, hvH_cr]⟩
          simp [hxH_c1, hpos_vH]
      omega
  exact ⟨{
    degCount_eq := hdc
    xX := xH
    vX := vH
    xX_deg := hxH_deg
    xX_unique := hxH_uniq
    no_iso := hH_noiso
    xXvX_adj := hxHvH_adj
    vX_deg := hvH_deg
    core_iso := hcore_iso
    mark_nbrs_biv := hH_biv
  }⟩

/-! ### Section 6: Opposite repairs, mark transfer, and simple-path parity induction -/

def MatchesSide {n : Nat} (G H : Graph n) (X : Graph n) (side : Bool) : Prop :=
  if side = false then Nonempty (Iso X G) else Nonempty (Iso X H)

theorem rivalProps_of_matchesSide {n : Nat} {G H X : Graph n} {x v : Fin n} {r : Nat}
    (hG : HasIsolatedOrdinaryMark G x v r) (D : EdgeDeckEq G H) {side : Bool}
    (hM : MatchesSide G H X side) : Nonempty (RivalProps G x v r X) := by
  cases side with
  | false =>
    obtain ⟨φ⟩ := hM
    exact ⟨rivalProps_of_iso (rivalProps_self hG) φ.symm⟩
  | true =>
    obtain ⟨φ⟩ := hM
    obtain ⟨hH⟩ := rivalProps_of_edgeDeckEq hG D
    exact ⟨rivalProps_of_iso hH φ.symm⟩

/-- Edge-deck pullback: assuming `¬ Nonempty (Iso G H)` and `EdgeDeckEq G H`, every edge deletion
    on any labeled copy of either rival admits an opposite repair to the other rival type. -/
theorem opposite_repair {n : Nat} {G H X : Graph n} (D : EdgeDeckEq G H)
    (hneq : ¬ Nonempty (Iso G H)) {side : Bool} (hM : MatchesSide G H X side)
    {u w : Fin n} (hadj : X.adj u w = true) :
    ∃ p q : Fin n, ∃ hpq : p ≠ q,
      X.adj p q = false ∧
      ¬ ((p = u ∧ q = w) ∨ (p = w ∧ q = u)) ∧
      MatchesSide G H ((X.delPair u w).addPair p q hpq) (!side) := by
  have huw : u ≠ w := by intro h; subst h; rw [X.loopless] at hadj; cases hadj
  -- Handle both sides uniformly via a local helper
  have hstep : ∀ {A B : Graph n}, EdgeDeckEq A B → ¬ Nonempty (Iso A B) →
      Iso X A →
      ∃ p q : Fin n, ∃ hpq : p ≠ q,
        X.adj p q = false ∧
        ¬ ((p = u ∧ q = w) ∨ (p = w ∧ q = u)) ∧
        Nonempty (Iso ((X.delPair u w).addPair p q hpq) B) := by
    intro A B DAB hAB φ
    let a := φ.toFun u
    let b := φ.toFun w
    have hab_ne : a ≠ b := fun he => huw (φ.injective he)
    have hab_adj : A.adj a b = true := by rw [φ.map_adj]; exact hadj
    let eA : { e : Edge n // A.hasEdge e = true } :=
      ⟨mkEdge a b hab_ne, by rw [A.hasEdge_mkEdge]; exact hab_adj⟩
    let fB := DAB.bij eA
    obtain ⟨ψ⟩ := DAB.card_iso eA
    -- Compose `X - uw ≅ A - ab ≅ B - fB`
    have hX_to_A : Iso (X.delPair u w) (A.delEdge eA.val) := by
      rw [A.delEdge_mkEdge]; exact φ.map_delPair u w
    let θ : Iso (X.delPair u w) (B.delPair fB.val.val.1 fB.val.val.2) := hX_to_A.trans ψ
    let p := θ.invFun fB.val.val.1
    let q := θ.invFun fB.val.val.2
    have hfB_adj : B.adj fB.val.val.1 fB.val.val.2 = true := fB.property
    have hfB_ne : fB.val.val.1 ≠ fB.val.val.2 := by
      intro h; rw [h, B.loopless] at hfB_adj; cases hfB_adj
    have hpq : p ≠ q := fun he => hfB_ne (by
      have := congrArg θ.toFun he; simpa [p, q, θ.right_inv] using this)
    -- `θ` lifts to an isomorphism `(X - uw) + pq ≅ (B - fB) + fB = B`!
    have hlift : Iso ((X.delPair u w).addPair p q hpq) B := by
      have h1 := θ.map_addPair p q hpq
      have htp : θ.toFun p = fB.val.val.1 := θ.right_inv _
      have htq : θ.toFun q = fB.val.val.2 := θ.right_inv _
      have hBeq : (B.delPair fB.val.val.1 fB.val.val.2).addPair (θ.toFun p) (θ.toFun q)
          (fun he => hpq (θ.injective he)) = B := by
        have hstep1 : (B.delPair fB.val.val.1 fB.val.val.2).addPair (θ.toFun p) (θ.toFun q)
            (fun he => hpq (θ.injective he)) =
            (B.delPair fB.val.val.1 fB.val.val.2).addPair fB.val.val.1 fB.val.val.2 hfB_ne := by
          ext i j; simp [Graph.addPair, htp, htq]
        rw [hstep1]
        exact B.addPair_delPair hfB_adj
      rw [hBeq] at h1
      exact h1
    -- `pq ≠ uw` (otherwise `X = (X - uw) + uw ≅ B`, giving `Iso A B`!)
    have hnot_uw : ¬ ((p = u ∧ q = w) ∨ (p = w ∧ q = u)) := by
      intro hsame
      have hXeq : (X.delPair u w).addPair p q hpq = X := by
        have h1 : (X.delPair u w).addPair p q hpq = (X.delPair u w).addPair u w huw := by
          ext i j; dsimp only [Graph.addPair]
          rcases hsame with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · simp [h1', h2']
          · by_cases h : (i = p ∧ j = q) ∨ (i = q ∧ j = p)
            · have h' : (i = u ∧ j = w) ∨ (i = w ∧ j = u) := by
                rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
                · exact Or.inr ⟨ha.trans h1', hb.trans h2'⟩
                · exact Or.inl ⟨ha.trans h2', hb.trans h1'⟩
              rw [ite_eq_left h, ite_eq_left h']
            · have h' : ¬ ((i = u ∧ j = w) ∨ (i = w ∧ j = u)) := by
                rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
                · exact h (Or.inr ⟨ha.trans h2'.symm, hb.trans h1'.symm⟩)
                · exact h (Or.inl ⟨ha.trans h1'.symm, hb.trans h2'.symm⟩)
              rw [ite_eq_right h, ite_eq_right h']
        rw [h1]; exact X.addPair_delPair hadj
      rw [hXeq] at hlift
      exact hAB ⟨φ.symm.trans hlift⟩
    -- `X.adj p q = false` (since `(X - uw).adj p q = (B - fB).adj fB.1 fB.2 = false` and `pq ≠ uw`)
    have hX_pq_false : X.adj p q = false := by
      have hcard_f : (X.delPair u w).adj p q = false := by
        have hm := θ.map_adj p q
        rw [θ.right_inv, θ.right_inv] at hm
        have hBf : (B.delPair fB.val.val.1 fB.val.val.2).adj fB.val.val.1 fB.val.val.2 = false := by
          simp [Graph.delPair]
        rw [hBf] at hm; exact hm.symm
      simp only [Graph.delPair] at hcard_f
      rw [ite_eq_right hnot_uw] at hcard_f
      exact hcard_f
    exact ⟨p, q, hpq, hX_pq_false, hnot_uw, ⟨hlift⟩⟩
  cases side with
  | false =>
    obtain ⟨φ⟩ := hM
    exact hstep D hneq φ
  | true =>
    obtain ⟨φ⟩ := hM
    have hneq' : ¬ Nonempty (Iso H G) := fun ⟨ψ⟩ => hneq ⟨ψ.symm⟩
    exact hstep D.symm hneq' φ

/-- Mark transfer step (`Ordinary.md`, lines 13–15):
    Deleting `vX a` at a bivalent neighbor `a` of the mark `vX` (with other neighbor `s`)
    forces an opposite repair `xX t` with `t ≠ vX`, `X.deg t = r`, making `a` the new leaf
    and `s` the new mark (`X.deg s ∈ {r, r + 1}`). -/
theorem mark_transfer {n : Nat} {G H X : Graph n} {x v : Fin n} {r : Nat}
    (hG : HasIsolatedOrdinaryMark G x v r) (D : EdgeDeckEq G H) (hneq : ¬ Nonempty (Iso G H))
    {side : Bool} (hM : MatchesSide G H X side)
    (hX : RivalProps G x v r X) {a s : Fin n}
    (ha_ne : a ≠ hX.xX) (hva : X.adj hX.vX a = true)
    (hs_ne : s ≠ hX.vX) (has_adj : X.adj a s = true) :
    ∃ t : Fin n, ∃ hxt : hX.xX ≠ t,
      t ≠ hX.vX ∧ t ≠ a ∧ X.deg t = r ∧ X.adj hX.xX t = false ∧
      (X.deg s = r ∨ X.deg s = r + 1) ∧
      let X' := (X.delPair hX.vX a).addPair hX.xX t hxt
      MatchesSide G H X' (!side) ∧
      X'.deg a = 1 ∧ X'.adj a s = true ∧ X'.deg s = r + 1 := by
  have ha_deg : X.deg a = 2 := hX.mark_nbrs_biv a ha_ne hva
  have hva_ne : hX.vX ≠ a := by intro h; subst h; rw [X.loopless] at hva; cases hva
  have hxXvX_ne : hX.xX ≠ hX.vX := by intro h; have h1 := hX.xXvX_adj; rw [h, X.loopless] at h1; cases h1
  have hsa_ne : s ≠ a := by intro h; subst h; rw [X.loopless] at has_adj; cases has_adj
  have hsx_ne : s ≠ hX.xX := by
    intro h; subst h
    have hx_a : X.adj hX.xX a = true := by rw [X.symm]; exact has_adj
    have hav : a = hX.vX := deg_eq_one_unique_nbr X hX.xX_deg hx_a hX.xXvX_adj
    exact hva_ne hav.symm
  obtain ⟨p, q, hpq, hXpq_false, hnot_va, hM'⟩ := opposite_repair D hneq hM hva
  let X' := (X.delPair hX.vX a).addPair p q hpq
  obtain ⟨hX'⟩ := rivalProps_of_matchesSide hG D hM'
  -- In `X - vX a`, both `xX` and `a` have degree 1!
  have hcx : (X.delPair hX.vX a).deg hX.xX = 1 := by
    rw [X.deg_delPair hva hX.xX]
    have hnot : ¬ (hX.xX = hX.vX ∨ hX.xX = a) := by
      rintro (h | h); exact hxXvX_ne h; exact ha_ne h.symm
    rw [ite_eq_right hnot, hX.xX_deg]
  have hca : (X.delPair hX.vX a).deg a = 1 := by
    rw [X.deg_delPair hva a]; simp [ha_deg]
  have hcv : (X.delPair hX.vX a).deg hX.vX = r := by
    rw [X.deg_delPair hva hX.vX]; simp [hX.vX_deg]
  have hcard_pq_false : (X.delPair hX.vX a).adj p q = false := by
    simp only [Graph.delPair]; rw [ite_eq_right hnot_va]; exact hXpq_false
  -- Since X' has a unique leaf, {p, q} must touch xX or a
  have htouch : (hX.xX = p ∨ hX.xX = q) ∨ (a = p ∨ a = q) := by
    by_cases hx_in : hX.xX = p ∨ hX.xX = q
    · exact Or.inl hx_in
    · by_cases ha_in : a = p ∨ a = q
      · exact Or.inr ha_in
      · exfalso
        have hx1' : X'.deg hX.xX = 1 := by
          dsimp only [X']; rw [Graph.deg_addPair _ hpq hcard_pq_false, ite_eq_right hx_in, hcx]
        have ha1' : X'.deg a = 1 := by
          dsimp only [X']; rw [Graph.deg_addPair _ hpq hcard_pq_false, ite_eq_right ha_in, hca]
        have heq := (hX'.xX_unique hX.xX hx1').trans (hX'.xX_unique a ha1').symm
        exact ha_ne heq.symm
  -- Rule out a ∈ {p, q}: if a ∈ {p, q} and xX ∉ {p, q}, then xX stays leaf, vX stays mark -> deg vX = r+1 -> p,q = vX,a!
  -- And if {p, q} = {xX, a}, then NEITHER xX nor a is a leaf (both deg 2) and X' has NO leaf at all!
  have ha_notin : ¬ (a = p ∨ a = q) := by
    intro ha_in
    by_cases hx_in : hX.xX = p ∨ hX.xX = q
    · -- {p, q} = {xX, a}: every vertex of X' has degree ≥ 2, contradicting `X'.deg hX'.xX = 1`!
      have hno1 : ∀ u : Fin n, 2 ≤ X'.deg u := by
        intro u
        dsimp only [X']; rw [Graph.deg_addPair _ hpq hcard_pq_false]
        by_cases hu : u = p ∨ u = q
        · rw [ite_eq_left hu]
          have hup : u = hX.xX ∨ u = a := by
            rcases hx_in with rfl | rfl
            · rcases ha_in with rfl | rfl
              · exact False.elim (ha_ne rfl)
              · exact hu
            · rcases ha_in with rfl | rfl
              · exact hu.symm
              · exact False.elim (ha_ne rfl)
          rcases hup with rfl | rfl
          · rw [hcx]; omega
          · rw [hca]; omega
        · rw [ite_eq_right hu]
          rw [X.deg_delPair hva u]
          by_cases huv_a : u = hX.vX ∨ u = a
          · rw [ite_eq_left huv_a]
            rcases huv_a with rfl | rfl
            · have := hX.vX_deg; have := hG.hr; omega
            · exact False.elim (hu ha_in)
          · rw [ite_eq_right huv_a]
            have hu_nex : u ≠ hX.xX := fun h => hu (h ▸ hx_in)
            have h1 := hX.no_iso u
            have hne1 : X.deg u ≠ 1 := fun he => hu_nex (hX.xX_unique u he)
            omega
      have hA : 2 ≤ X'.deg hX'.xX := hno1 hX'.xX
      have hB : X'.deg hX'.xX = 1 := hX'.xX_deg
      omega
    · -- a ∈ {p, q} and xX ∉ {p, q}: xX stays the unique leaf of X'!
      have hx1' : X'.deg hX.xX = 1 := by
        dsimp only [X']; rw [Graph.deg_addPair _ hpq hcard_pq_false, ite_eq_right hx_in, hcx]
      have hx_eq : hX'.xX = hX.xX := (hX'.xX_unique hX.xX hx1').symm
      have hxv_X' : X'.adj hX.xX hX.vX = true := by
        dsimp only [X', Graph.addPair, Graph.delPair]
        by_cases h1 : (hX.xX = p ∧ hX.vX = q) ∨ (hX.xX = q ∧ hX.vX = p)
        · simp [h1]
        · rw [ite_eq_right h1]
          have h2 : ¬ ((hX.xX = hX.vX ∧ hX.vX = a) ∨ (hX.xX = a ∧ hX.vX = hX.vX)) := by
            rintro (⟨h', _⟩ | ⟨h', _⟩); exact hxXvX_ne h'; exact ha_ne h'.symm
          rw [ite_eq_right h2]; exact hX.xXvX_adj
      have hv_eq : hX'.vX = hX.vX := by
        have h1 : X'.adj hX.xX hX'.vX = true := by rw [← hx_eq]; exact hX'.xXvX_adj
        exact deg_eq_one_unique_nbr X' hx1' h1 hxv_X'
      have hv_deg' : X'.deg hX.vX = r + 1 := by rw [← hv_eq]; exact hX'.vX_deg
      dsimp only [X'] at hv_deg'
      rw [Graph.deg_addPair _ hpq hcard_pq_false] at hv_deg'
      have hv_in : hX.vX = p ∨ hX.vX = q := by
        by_cases hv : hX.vX = p ∨ hX.vX = q
        · exact hv
        · rw [ite_eq_right hv, hcv] at hv_deg'; omega
      -- Now both `a ∈ {p, q}` and `vX ∈ {p, q}`, so `{p, q} = {vX, a}`, contradicting `hnot_va`!
      rcases hv_in with rfl | rfl
      · rcases ha_in with rfl | rfl
        · exact hva_ne rfl
        · exact hnot_va (Or.inl ⟨rfl, rfl⟩)
      · rcases ha_in with rfl | rfl
        · exact hnot_va (Or.inr ⟨rfl, rfl⟩)
        · exact hva_ne rfl
  -- Therefore `xX ∈ {p, q}` and `a ∉ {p, q}`! Normalize `p = xX, q = t`!
  have hx_in : hX.xX = p ∨ hX.xX = q := by
    rcases htouch with h | h
    · exact h
    · exact False.elim (ha_notin h)
  have hnorm : ∃ t : Fin n, ∃ hxt : hX.xX ≠ t,
      t ≠ a ∧ X.adj hX.xX t = false ∧
      (X.delPair hX.vX a).addPair hX.xX t hxt = X' := by
    rcases hx_in with rfl | rfl
    · refine ⟨q, hpq, fun h => ha_notin (Or.inr h.symm), hXpq_false, rfl⟩
    · refine ⟨p, hpq.symm, fun h => ha_notin (Or.inl h.symm), by rw [X.symm]; exact hXpq_false, ?_⟩
      exact Graph.addPair_comm _ _ _ hpq.symm
  obtain ⟨t, hxt, hta, hXxt_false, hX'eq⟩ := hnorm
  have hcard_xt_false : (X.delPair hX.vX a).adj hX.xX t = false := by
    simp only [Graph.delPair]
    have hnot : ¬ ((hX.xX = hX.vX ∧ t = a) ∨ (hX.xX = a ∧ t = hX.vX)) := by
      rintro (⟨h1, _⟩ | ⟨h1, _⟩); exact hxXvX_ne h1; exact ha_ne h1.symm
    rw [ite_eq_right hnot]; exact hXxt_false
  have htv_ne : t ≠ hX.vX := by
    intro h; subst h; rw [hX.xXvX_adj] at hXxt_false; cases hXxt_false
  -- Determine `X.deg t = r` by comparing `degCount` of `X` and `X'`!
  -- Wait: EVERY vertex u ∉ {hX.vX, a, hX.xX, t} has X'.deg u = X.deg u!
  -- `xX` goes 1 -> 2, `a` goes 2 -> 1 (those two cancel in degCount!).
  -- `vX` goes r+1 -> r, `t` goes d_t -> d_t + 1!
  -- For `degCount X' = degCount X`, `{r+1, d_t}` must equal `{r, d_t + 1}`, forcing `d_t = r`!
  -- Proved in 10 lines via `sqDegSum X' = sqDegSum X`!
  have ht_deg : X.deg t = r := by
    have hsq_eq : X'.sqDegSum = X.sqDegSum :=
      sqDegSum_eq_of_degCount_eq (fun d => by rw [hX'.degCount_eq d, hX.degCount_eq d])
    -- Wait: compare `sqDegSum` of `X'` vs `X - vX a` vs `X`!
    -- Even simpler: `sqDegSum (Y + uv) = sqDegSum Y + 2*(deg u + deg v + 1)`!
    -- Even simpler: compare `X'.degCount (X.deg t + 1)` or directly `sqDegSum`:
    -- In `X → X - vX a`: vX drops `r+1 → r` (loss `2r+1`), a drops `2 → 1` (loss `3`), total loss `2r + 4`.
    -- In `X - vX a → X'`: xX rises `1 → 2` (gain `3`), t rises `d_t → d_t + 1` (gain `2 d_t + 1`), total gain `2 d_t + 4`!
    -- Equal `sqDegSum` IMMEDIATELY gives `2 d_t + 4 = 2 r + 4 ⇒ d_t = r`!!
    -- OH!! THAT IS LITERALLY 10 LINES!!
    have hsq_del : ∀ (Y : Graph n) (u1 u2 : Fin n), Y.adj u1 u2 = true →
        Y.sqDegSum + 2 = (Y.delPair u1 u2).sqDegSum + 2 * Y.deg u1 + 2 * Y.deg u2 := by
      intro Y u1 u2 h12
      have hu12 : u1 ≠ u2 := by intro h; subst h; rw [Y.loopless] at h12; cases h12
      have hpos1 : 1 ≤ Y.deg u1 := (finCount_pos_iff (fun w => Y.adj u1 w)).mpr ⟨u2, h12⟩
      have hpos2 : 1 ≤ Y.deg u2 :=
        (finCount_pos_iff (fun w => Y.adj u2 w)).mpr ⟨u1, by rw [Y.symm]; exact h12⟩
      let f : Fin n → Nat := fun u => Y.deg u * Y.deg u
      let g : Fin n → Nat := fun u => (Y.delPair u1 u2).deg u * (Y.delPair u1 u2).deg u
      let f1 : Fin n → Nat := fun u => if u = u1 then (Y.deg u1 - 1) * (Y.deg u1 - 1) else f u
      have hu1 := finSum_update f u1 ((Y.deg u1 - 1) * (Y.deg u1 - 1))
      have hu2 := finSum_update f1 u2 ((Y.deg u2 - 1) * (Y.deg u2 - 1))
      have hf1_u2 : f1 u2 = f u2 := by dsimp only [f1]; rw [ite_eq_right hu12.symm]
      have hcongr : finSum (fun u => if u = u2 then (Y.deg u2 - 1) * (Y.deg u2 - 1) else f1 u) = finSum g := by
        apply finSum_congr; intro u
        by_cases h2 : u = u2
        · subst h2; simp only [↓reduceIte, g]; rw [Y.deg_delPair h12 u]; simp
        · rw [ite_eq_right h2]; dsimp only [f1]
          by_cases h1 : u = u1
          · subst h1; simp only [↓reduceIte, g]; rw [Y.deg_delPair h12 u]; simp
          · rw [ite_eq_right h1]; dsimp only [f, g]; rw [Y.deg_delPair h12 u]
            have hnot : ¬ (u = u1 ∨ u = u2) := by rintro (h | h); exact h1 h; exact h2 h
            rw [ite_eq_right hnot]
      rw [hcongr, hf1_u2] at hu2
      have hsq_id : ∀ d : Nat, 1 ≤ d → d * d + 1 = (d - 1) * (d - 1) + 2 * d := by
        intro d hd; cases d with
        | zero => omega
        | succ k =>
          have h1 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
          have h2 : (k + 1 - 1) * (k + 1 - 1) = k * k := rfl
          omega
      have h1sq := hsq_id (Y.deg u1) hpos1
      have h2sq := hsq_id (Y.deg u2) hpos2
      change finSum f + 2 = finSum g + 2 * Y.deg u1 + 2 * Y.deg u2
      change finSum f1 + Y.deg u1 * Y.deg u1 = finSum f + (Y.deg u1 - 1) * (Y.deg u1 - 1) at hu1
      change finSum g + Y.deg u2 * Y.deg u2 = finSum f1 + (Y.deg u2 - 1) * (Y.deg u2 - 1) at hu2
      omega
    have hX_del := hsq_del X hX.vX a hva
    have hX'_xt_adj : X'.adj hX.xX t = true := by rw [← hX'eq]; simp [Graph.addPair]
    have hX'_del := hsq_del X' hX.xX t hX'_xt_adj
    have hX'_back : X'.delPair hX.xX t = X.delPair hX.vX a := by
      rw [← hX'eq]; exact Graph.delPair_addPair _ hxt hcard_xt_false
    rw [hX'_back] at hX'_del
    have hx'_deg : X'.deg hX.xX = 2 := by
      rw [← hX'eq, Graph.deg_addPair _ hxt hcard_xt_false, ite_eq_left (Or.inl rfl), hcx]
    have ht'_deg : X'.deg t = X.deg t + 1 := by
      rw [← hX'eq, Graph.deg_addPair _ hxt hcard_xt_false, ite_eq_left (Or.inr rfl), X.deg_delPair hva t]
      have hnot : ¬ (t = hX.vX ∨ t = a) := by rintro (h | h); exact htv_ne h; exact hta h
      rw [ite_eq_right hnot]
    rw [hX.vX_deg, ha_deg] at hX_del
    rw [hx'_deg, ht'_deg] at hX'_del
    omega
  -- Now `a` is the unique leaf of X', `s` is its neighbor in X', so `s = hX'.vX` and `X'.deg s = r + 1`!
  have ha1' : X'.deg a = 1 := by
    rw [← hX'eq, Graph.deg_addPair _ hxt hcard_xt_false]
    have hnot : ¬ (a = hX.xX ∨ a = t) := by rintro (h | h); exact ha_ne h; exact hta h.symm
    rw [ite_eq_right hnot, hca]
  have has' : X'.adj a s = true := by
    rw [← hX'eq]; dsimp only [Graph.addPair, Graph.delPair]
    by_cases h1 : (a = hX.xX ∧ s = t) ∨ (a = t ∧ s = hX.xX)
    · rw [ite_eq_left h1]
    · rw [ite_eq_right h1]
      have h2 : ¬ ((a = hX.vX ∧ s = a) ∨ (a = a ∧ s = hX.vX)) := by
        rintro (⟨h', _⟩ | ⟨_, h'⟩); exact hva_ne h'.symm; exact hs_ne h'
      rw [ite_eq_right h2]; exact has_adj
  have ha_eq : hX'.xX = a := (hX'.xX_unique a ha1').symm
  have hs_eq : hX'.vX = s := by
    have h1 := hX'.xXvX_adj
    rw [ha_eq] at h1
    exact deg_eq_one_unique_nbr X' ha1' h1 has'
  have hs_deg' : X'.deg s = r + 1 := by rw [← hs_eq]; exact hX'.vX_deg
  have hs_deg : X.deg s = r ∨ X.deg s = r + 1 := by
    have h1 := hs_deg'
    rw [← hX'eq, Graph.deg_addPair _ hxt hcard_xt_false, X.deg_delPair hva s] at h1
    have hnot_va_s : ¬ (s = hX.vX ∨ s = a) := by rintro (h | h); exact hs_ne h; exact hsa_ne h
    rw [ite_eq_right hnot_va_s] at h1
    by_cases hst : s = hX.xX ∨ s = t
    · rw [ite_eq_left hst] at h1; left; omega
    · rw [ite_eq_right hst] at h1; right; omega
  refine ⟨t, hxt, htv_ne, hta, ht_deg, hXxt_false, hs_deg, ?_, ?_, ?_, ?_⟩
  · rw [hX'eq]; exact hM'
  · rw [hX'eq]; exact ha1'
  · rw [hX'eq]; exact has'
  · rw [hX'eq]; exact hs_deg'

/-- Simple path predicate (walk in `X - x0` with no repeated vertices). -/
def NoDup {α : Type} : List α → Prop
  | [] => True
  | a :: rest => a ∉ rest ∧ NoDup rest

/-- Prune any core walk into a simple (`NoDup`) core walk on a subset of its vertices. -/
theorem coreWalk_to_simple {n : Nat} {G : Graph n} {x u w : Fin n} :
    ∀ (p : List (Fin n)), IsCoreWalk G x p → walkEnds p = some (u, w) →
      ∃ q : List (Fin n), IsCoreWalk G x q ∧ walkEnds q = some (u, w) ∧ NoDup q ∧
        ∀ z, z ∈ q → z ∈ p := by
  intro p
  generalize hlen : p.length = L
  induction L using Nat.strongRecOn generalizing p u with
  | ind L ih =>
    intro hwalk hends
    cases p with
    | nil => exact False.elim hwalk
    | cons a rest =>
      cases rest with
      | nil =>
        exact ⟨[a], hwalk, hends, ⟨(fun h => by cases h), trivial⟩, fun z hz => hz⟩
      | cons b rest' =>
        have hwe_head : ∀ (c : Fin n) (cs : List (Fin n)) (u0 w0 : Fin n),
            walkEnds (c :: cs) = some (u0, w0) → c = u0 := by
          intro c cs u0 w0 hwe
          cases cs with
          | nil => simp only [walkEnds, Option.some.injEq, Prod.mk.injEq] at hwe; exact hwe.1
          | cons c1 cs' =>
            simp only [walkEnds] at hwe
            cases h2 : walkEnds (c1 :: cs') with
            | none => rw [h2] at hwe; cases hwe
            | some pr => rw [h2] at hwe; simp only [Option.some.injEq, Prod.mk.injEq] at hwe; exact hwe.1
        have hgen : ∀ (zs : List (Fin n)), IsCoreWalk G x zs →
            (∃ z0, walkEnds zs = some (z0, w)) → a ∈ zs →
            ∃ suf : List (Fin n), IsCoreWalk G x (a :: suf) ∧
              walkEnds (a :: suf) = some (a, w) ∧ (a :: suf).length ≤ zs.length ∧
              ∀ z, z ∈ a :: suf → z ∈ zs := by
          intro zs
          induction zs with
          | nil => intro hw; exact False.elim hw
          | cons z zs' ihz =>
            intro hw hlast hmemz
            cases hmemz with
            | head =>
              refine ⟨zs', hw, ?_, Nat.le_refl _, fun y hy => hy⟩
              obtain ⟨z0, hz0⟩ := hlast
              cases zs' with
              | nil =>
                simp only [walkEnds, Option.some.injEq, Prod.mk.injEq] at hz0 ⊢
                exact ⟨trivial, hz0.2⟩
              | cons z1 zs'' =>
                simp only [walkEnds] at hz0 ⊢
                cases hwe : walkEnds (z1 :: zs'') with
                | none => rw [hwe] at hz0; cases hz0
                | some pr =>
                  rcases pr with ⟨p1, p2⟩
                  rw [hwe] at hz0
                  simp only [Option.some.injEq, Prod.mk.injEq] at hz0 ⊢
                  exact ⟨trivial, hz0.2⟩
            | tail _ hmem' =>
              cases zs' with
              | nil => cases hmem'
              | cons z1 zs'' =>
                obtain ⟨z0, hz0⟩ := hlast
                simp only [walkEnds] at hz0
                cases hwe : walkEnds (z1 :: zs'') with
                | none => rw [hwe] at hz0; cases hz0
                | some pr =>
                  rcases pr with ⟨p1, p2⟩
                  rw [hwe] at hz0
                  have hpr2 : p2 = w := by
                    simp only [Option.some.injEq, Prod.mk.injEq] at hz0; exact hz0.2
                  obtain ⟨suf, hs1, hs2, hs3, hs4⟩ := ihz hw.2.2 ⟨p1, by rw [hwe, hpr2]⟩ hmem'
                  exact ⟨suf, hs1, hs2, by simp only [List.length_cons] at hs3 ⊢; omega, fun y hy => List.Mem.tail z (hs4 y hy)⟩
        have hau : a = u := hwe_head a (b :: rest') u w hends
        subst hau
        have hlast_b : walkEnds (b :: rest') = some (b, w) := by
          simp only [walkEnds] at hends
          cases hwe : walkEnds (b :: rest') with
          | none => rw [hwe] at hends; cases hends
          | some pr =>
            rcases pr with ⟨p1, p2⟩
            rw [hwe] at hends
            simp only [Option.some.injEq, Prod.mk.injEq] at hends
            have hb1 : b = p1 := hwe_head b rest' p1 p2 hwe
            rw [hb1, hends.2]
        by_cases hmem : a ∈ b :: rest'
        · obtain ⟨suf, hs1, hs2, hs3, hs4⟩ := hgen (b :: rest') hwalk.2.2 ⟨b, hlast_b⟩ hmem
          obtain ⟨q, hq1, hq2, hq3, hq4⟩ := ih (a :: suf).length (by simp only [List.length_cons] at hlen hs3 ⊢; omega) (a :: suf) rfl hs1 hs2
          exact ⟨q, hq1, hq2, hq3, fun z hz => List.Mem.tail a (hs4 z (hq4 z hz))⟩
        · obtain ⟨q', hq'1, hq'2, hq'3, hq'4⟩ :=
            ih (b :: rest').length (by simp only [List.length_cons] at hlen ⊢; omega) (b :: rest') rfl hwalk.2.2 hlast_b
          have ha_not_q' : a ∉ q' := fun h => hmem (hq'4 a h)
          cases q' with
          | nil => exact False.elim hq'1
          | cons q0 qrest =>
            have hq0b : q0 = b := hwe_head q0 qrest b w hq'2
            subst hq0b
            refine ⟨a :: q0 :: qrest, ⟨hwalk.1, hwalk.2.1, hq'1⟩, ?_, ⟨ha_not_q', hq'3⟩, ?_⟩
            · simp only [walkEnds, hq'2]
            · intro z hz
              cases hz with
              | head => exact List.Mem.head _
              | tail _ hz' => exact List.Mem.tail a (hq'4 z hz')

/-- For any edge `ab` in `C = G - x` and connected `C`, there is a simple core walk from `v`
    whose last two vertices are either `(a, b)` or `(b, a)`. -/
theorem coreEdge_simple_path {n : Nat} {G : Graph n} {x v : Fin n} {r : Nat}
    (hG : HasIsolatedOrdinaryMark G x v r) {a b : Fin n}
    (ha : a ≠ x) (hb : b ≠ x) (hab : G.adj a b = true) :
    ∃ p : List (Fin n), IsCoreWalk G x p ∧ NoDup p ∧
      ((walkEnds p = some (v, b) ∧ ∃ pref, p = pref ++ [a, b]) ∨
       (walkEnds p = some (v, a) ∧ ∃ pref, p = pref ++ [b, a])) := by
  have hvx : v ≠ x := by intro h; have h1 := hG.xv_adj; rw [h, G.loopless] at h1; cases h1
  have hab_ne : a ≠ b := by intro h; subst h; rw [G.loopless] at hab; cases hab
  obtain ⟨p0, hp0w, hp0e⟩ := hG.core_conn v a hvx ha
  obtain ⟨p, hpw, hpe, hpnd, _⟩ := coreWalk_to_simple p0 hp0w hp0e
  -- Helper: appending one adjacent vertex `z ≠ x` to a simple core walk ending at `last`
  have happend : ∀ (q : List (Fin n)) (u0 last z : Fin n),
      IsCoreWalk G x q → walkEnds q = some (u0, last) → NoDup q →
      z ≠ x → z ∉ q → G.adj last z = true →
      IsCoreWalk G x (q ++ [z]) ∧ walkEnds (q ++ [z]) = some (u0, z) ∧ NoDup (q ++ [z]) := by
    intro q
    induction q with
    | nil => intro _ _ _ h; exact False.elim h
    | cons c cs ih =>
      intro u0 last z hcw hwe hnd hzx hznot hadj
      cases cs with
      | nil =>
        simp only [walkEnds, Option.some.injEq, Prod.mk.injEq] at hwe
        rcases hwe with ⟨rfl, rfl⟩
        refine ⟨⟨hcw, hadj, hzx⟩, rfl, ⟨?_, ⟨(fun h => by cases h), trivial⟩⟩⟩
        intro hmem; cases hmem with
        | head => exact hznot (List.Mem.head _)
        | tail _ h => cases h
      | cons c1 cs' =>
        simp only [walkEnds] at hwe
        cases hwe1 : walkEnds (c1 :: cs') with
        | none => rw [hwe1] at hwe; cases hwe
        | some pr =>
          rcases pr with ⟨p1, p2⟩
          rw [hwe1] at hwe
          simp only [Option.some.injEq, Prod.mk.injEq] at hwe
          have hcu0 : c = u0 := hwe.1
          have hplast : p2 = last := hwe.2
          have hznot' : z ∉ c1 :: cs' := fun h => hznot (List.Mem.tail c h)
          obtain ⟨hw', he', hnd'⟩ := ih p1 last z hcw.2.2 (by rw [hwe1, hplast]) hnd.2 hzx hznot' hadj
          refine ⟨⟨hcw.1, hcw.2.1, hw'⟩, ?_, ⟨?_, hnd'⟩⟩
          · simp only [List.cons_append, walkEnds] at he' ⊢
            rw [he', hcu0]
          · intro hmem
            have hcases : c ∈ (c1 :: cs') ∨ c ∈ [z] := List.mem_append.mp hmem
            rcases hcases with h1 | h2
            · exact hnd.1 h1
            · cases h2 with
              | head => exact hznot (List.Mem.head _)
              | tail _ h => cases h
  -- Helper: split any simple core walk at a member `b ∈ q` to get prefix ending at `b` not containing `a` (when `last = a ≠ b`)
  have hprefix : ∀ (q : List (Fin n)) (u0 : Fin n),
      IsCoreWalk G x q → walkEnds q = some (u0, a) → NoDup q → b ∈ q →
      ∃ q' : List (Fin n), IsCoreWalk G x q' ∧ walkEnds q' = some (u0, b) ∧ NoDup q' ∧
        a ∉ q' ∧ ∀ z, z ∈ q' → z ∈ q := by
    intro q
    induction q with
    | nil => intro _ h; exact False.elim h
    | cons c cs ih =>
      intro u0 hcw hwe hnd hmem
      cases cs with
      | nil =>
        simp only [walkEnds, Option.some.injEq, Prod.mk.injEq] at hwe
        rcases hwe with ⟨rfl, rfl⟩
        cases hmem with
        | head => exact False.elim (hab_ne rfl)
        | tail _ h => cases h
      | cons c1 cs' =>
        simp only [walkEnds] at hwe
        cases hwe1 : walkEnds (c1 :: cs') with
        | none => rw [hwe1] at hwe; cases hwe
        | some pr =>
          rcases pr with ⟨p1, p2⟩
          rw [hwe1] at hwe
          simp only [Option.some.injEq, Prod.mk.injEq] at hwe
          have hcu0 : c = u0 := hwe.1
          have hpa : p2 = a := hwe.2
          subst hcu0
          cases hmem with
          | head =>
            refine ⟨[b], hcw.1, rfl, ⟨(fun h => by cases h), trivial⟩, ?_, ?_⟩
            · intro h; cases h with
              | head => exact hab_ne rfl
              | tail _ h' => cases h'
            · intro z hz; cases hz with
              | head => exact List.Mem.head _
              | tail _ h' => cases h'
          | tail _ hmem' =>
            have hca : c ≠ a := by
              have ha_in : a ∈ c1 :: cs' := by
                clear ih hmem' hnd hcw hwe
                have hlast_mem : ∀ (ys : List (Fin n)) (y0 y1 : Fin n),
                    walkEnds ys = some (y0, y1) → y1 ∈ ys := by
                  intro ys; induction ys with
                  | nil => intro _ _ h; cases h
                  | cons y ys' ihy =>
                    intro y0 y1 hy
                    cases ys' with
                    | nil =>
                      simp only [walkEnds, Option.some.injEq, Prod.mk.injEq] at hy
                      rw [← hy.2]; exact List.Mem.head _
                    | cons y' ys'' =>
                      simp only [walkEnds] at hy
                      cases h2 : walkEnds (y' :: ys'') with
                      | none => rw [h2] at hy; cases hy
                      | some pr2 =>
                        rcases pr2 with ⟨r1, r2⟩
                        rw [h2] at hy; simp only [Option.some.injEq, Prod.mk.injEq] at hy
                        exact List.Mem.tail y (ihy r1 y1 (by rw [h2, hy.2]))
                exact hlast_mem (c1 :: cs') p1 a (by rw [hwe1, hpa])
              intro he; subst he; exact hnd.1 ha_in
            obtain ⟨q', hq'w, hq'e, hq'nd, hq'na, hq'sub⟩ :=
              ih p1 hcw.2.2 (by rw [hwe1, hpa]) hnd.2 hmem'
            have hc_not_q' : c ∉ q' := fun h => hnd.1 (hq'sub c h)
            cases q' with
            | nil => exact False.elim hq'w
            | cons q0 qrest =>
              have hq0_eq : q0 = c1 := by
                have h1 : q0 = p1 := by
                  cases qrest with
                  | nil => simp only [walkEnds, Option.some.injEq, Prod.mk.injEq] at hq'e; exact hq'e.1
                  | cons q1 qr =>
                    simp only [walkEnds] at hq'e
                    cases h2 : walkEnds (q1 :: qr) with
                    | none => rw [h2] at hq'e; cases hq'e
                    | some pr2 =>
                      rcases pr2 with ⟨_, _⟩
                      rw [h2] at hq'e; simp only [Option.some.injEq, Prod.mk.injEq] at hq'e; exact hq'e.1
                have h2 : c1 = p1 := by
                  cases cs' with
                  | nil => simp only [walkEnds, Option.some.injEq, Prod.mk.injEq] at hwe1; exact hwe1.1
                  | cons c2 cs'' =>
                    simp only [walkEnds] at hwe1
                    cases h3 : walkEnds (c2 :: cs'') with
                    | none => rw [h3] at hwe1; cases hwe1
                    | some pr2 =>
                      rcases pr2 with ⟨_, _⟩
                      rw [h3] at hwe1; simp only [Option.some.injEq, Prod.mk.injEq] at hwe1; exact hwe1.1
                exact h1.trans h2.symm
              subst hq0_eq
              refine ⟨c :: q0 :: qrest, ⟨hcw.1, hcw.2.1, hq'w⟩, ?_, ⟨hc_not_q', hq'nd⟩, ?_, ?_⟩
              · simp only [walkEnds, hq'e]
              · intro ham; cases ham with
                | head => exact hca rfl
                | tail _ h' => exact hq'na h'
              · intro z hz; cases hz with
                | head => exact List.Mem.head _
                | tail _ h' => exact List.Mem.tail c (hq'sub z h')
  have hsplit_last : ∀ (q : List (Fin n)) (u0 z : Fin n),
      walkEnds q = some (u0, z) → ∃ pref, q = pref ++ [z] := by
    intro q; induction q with
    | nil => intro _ _ h; cases h
    | cons c cs ih =>
      intro u0 z h
      cases cs with
      | nil =>
        simp only [walkEnds, Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨[], by rw [h.2]; rfl⟩
      | cons c1 cs' =>
        simp only [walkEnds] at h
        cases h1 : walkEnds (c1 :: cs') with
        | none => rw [h1] at h; cases h
        | some pr =>
          rcases pr with ⟨p1, p2⟩
          rw [h1] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨pref, hpref⟩ := ih p1 z (by rw [h1, h.2])
          exact ⟨c :: pref, by rw [hpref]; rfl⟩
  by_cases hbp : b ∈ p
  · obtain ⟨q', hq'w, hq'e, hq'nd, hq'na, _⟩ := hprefix p v hpw hpe hpnd hbp
    have hba : G.adj b a = true := by rw [G.symm]; exact hab
    obtain ⟨hw', he', hnd'⟩ := happend q' v b a hq'w hq'e hq'nd ha hq'na hba
    obtain ⟨pref, hpref⟩ := hsplit_last q' v b hq'e
    refine ⟨q' ++ [a], hw', hnd', Or.inr ⟨he', pref, ?_⟩⟩
    rw [hpref, List.append_assoc]; rfl
  · obtain ⟨hw', he', hnd'⟩ := happend p v a b hpw hpe hpnd hb hbp hab
    obtain ⟨pref, hpref⟩ := hsplit_last p v a hpe
    refine ⟨p ++ [b], hw', hnd', Or.inl ⟨he', pref, ?_⟩⟩
    rw [hpref, List.append_assoc]; rfl

theorem coreWalk_head_ne {n : Nat} {X : Graph n} {x0 u : Fin n} {rest : List (Fin n)}
    (hw : IsCoreWalk X x0 (u :: rest)) : u ≠ x0 := by
  cases rest with
  | nil => exact hw
  | cons _ _ => exact hw.1

/-- Alternating simple-path mark-transfer induction (`Ordinary.md`, lines 17–19):
    Starting at any rival state `X` with current mark `vX` (leaf `xX`), along ANY simple walk
    `p` in `X - xX` starting at `vX`, every vertex at even index has `X.deg ∈ {r, r + 1}`
    and every vertex at odd index has `X.deg = 2`! -/
theorem path_parity_induction {n : Nat} {G H : Graph n} {x v : Fin n} {r : Nat}
    (hG : HasIsolatedOrdinaryMark G x v r) (D : EdgeDeckEq G H) (hneq : ¬ Nonempty (Iso G H)) :
    ∀ (k : Nat) (X : Graph n) (side : Bool), MatchesSide G H X side →
      ∀ (hX : RivalProps G x v r X) (p : List (Fin n)),
      p.length ≤ k →
      IsCoreWalk X hX.xX p → NoDup p →
      (∃ w, walkEnds p = some (hX.vX, w)) →
      ∀ (j : Nat) (hj : j < p.length),
        if j % 2 = 0 then (X.deg (p[j]'hj) = r ∨ X.deg (p[j]'hj) = r + 1)
        else X.deg (p[j]'hj) = 2 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro X side hM hX p hlen hwalk hnd hends j hj
    cases p with
    | nil => cases hj
    | cons u0 rest =>
      have hu0 : u0 = hX.vX := by
        obtain ⟨w, hw⟩ := hends
        cases rest with
        | nil => simp only [walkEnds, Option.some.injEq, Prod.mk.injEq] at hw; exact hw.1
        | cons u1 rest' =>
          simp only [walkEnds] at hw
          cases h2 : walkEnds (u1 :: rest') with
          | none => rw [h2] at hw; cases hw
          | some pr => rw [h2] at hw; simp only [Option.some.injEq, Prod.mk.injEq] at hw; exact hw.1
      subst hu0
      cases j with
      | zero =>
        simp only [Nat.zero_mod, ↓reduceIte, List.getElem_cons_zero]
        right; exact hX.vX_deg
      | succ j1 =>
        cases rest with
        | nil => simp at hj
        | cons u1 rest' =>
          have hu1_nex : u1 ≠ hX.xX := coreWalk_head_ne hwalk.2.2
          have hu1_biv : X.deg u1 = 2 := hX.mark_nbrs_biv u1 hu1_nex hwalk.2.1
          cases j1 with
          | zero =>
            simp only [List.getElem_cons_succ, List.getElem_cons_zero]
            exact hu1_biv
          | succ j2 =>
            cases rest' with
            | nil => simp only [List.length_cons, List.length_nil] at hj; omega
            | cons u2 rest'' =>
              -- Perform one `mark_transfer` step from `hX.vX` along `u1` to `u2`!
              have hu2_ne_vX : u2 ≠ hX.vX := by
                intro he; subst he; exact hnd.1 (List.Mem.tail u1 (List.Mem.head _))
              have hu1u2 : X.adj u1 u2 = true := hwalk.2.2.2.1
              obtain ⟨t, hxt, htv, htu1, ht_deg, hXxt_false, _, hM', hu1_leaf', hu1u2', hu2_deg'⟩ :=
                mark_transfer hG D hneq hM hX hu1_nex hwalk.2.1 hu2_ne_vX hu1u2
              let X' := (X.delPair hX.vX u1).addPair hX.xX t hxt
              obtain ⟨hX'⟩ := rivalProps_of_matchesSide hG D hM'
              have hX'_leaf : hX'.xX = u1 := (hX'.xX_unique u1 hu1_leaf').symm
              have hX'_mark : hX'.vX = u2 := by
                have h1 := hX'.xXvX_adj
                rw [hX'_leaf] at h1
                exact deg_eq_one_unique_nbr X' hu1_leaf' h1 hu1u2'
              -- Show `u2 :: rest''` is still a simple core walk in `X' - hX'.xX` starting at `hX'.vX = u2`!
              have hnd2 : NoDup (u2 :: rest'') := hnd.2.2
              have hu1_notin : u1 ∉ u2 :: rest'' := hnd.2.1
              have hvX_notin : hX.vX ∉ u2 :: rest'' := fun h => hnd.1 (List.Mem.tail u1 h)
              -- Every consecutive edge in `u2 :: rest''` avoids `{hX.vX, u1}`, so it persists in `X'`!
              have hwalk_sub : ∀ (qs : List (Fin n)),
                  IsCoreWalk X hX.xX qs → hX.vX ∉ qs → u1 ∉ qs → IsCoreWalk X' hX'.xX qs := by
                intro qs
                induction qs with
                | nil => intro h; exact False.elim h
                | cons a qs' ihq =>
                  intro hcw hnv hnu1
                  cases qs' with
                  | nil =>
                    rw [hX'_leaf]; intro he; subst he; exact hnu1 (List.Mem.head _)
                  | cons b qs'' =>
                    refine ⟨?_, ?_, ihq hcw.2.2 (fun h => hnv (List.Mem.tail a h)) (fun h => hnu1 (List.Mem.tail a h))⟩
                    · rw [hX'_leaf]; intro he; subst he; exact hnu1 (List.Mem.head _)
                    · dsimp only [X', Graph.addPair, Graph.delPair]
                      by_cases h1 : (a = hX.xX ∧ b = t) ∨ (a = t ∧ b = hX.xX)
                      · rw [ite_eq_left h1]
                      · rw [ite_eq_right h1]
                        have h2 : ¬ ((a = hX.vX ∧ b = u1) ∨ (a = u1 ∧ b = hX.vX)) := by
                          rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
                          · exact hnv (List.Mem.head _)
                          · exact hnu1 (List.Mem.head _)
                        rw [ite_eq_right h2]; exact hcw.2.1
              have hwalk2 : IsCoreWalk X' hX'.xX (u2 :: rest'') :=
                hwalk_sub (u2 :: rest'') hwalk.2.2.2.2 hvX_notin hu1_notin
              have hends2 : ∃ w, walkEnds (u2 :: rest'') = some (hX'.vX, w) := by
                rw [hX'_mark]
                obtain ⟨w, hw⟩ := hends
                simp only [walkEnds] at hw
                cases h2 : walkEnds (u2 :: rest'') with
                | none => rw [h2] at hw; cases hw
                | some pr2 =>
                  rcases pr2 with ⟨p1, p2⟩
                  have hpr21 : p1 = u2 := by
                    cases rest'' with
                    | nil => simp only [walkEnds, Option.some.injEq, Prod.mk.injEq] at h2; exact h2.1.symm
                    | cons u3 rest''' =>
                      simp only [walkEnds] at h2
                      cases h3 : walkEnds (u3 :: rest''') with
                      | none => rw [h3] at h2; cases h2
                      | some pr3 =>
                        rcases pr3 with ⟨_, _⟩
                        rw [h3] at h2; simp only [Option.some.injEq, Prod.mk.injEq] at h2; exact h2.1.symm
                  exact ⟨p2, by rw [hpr21]⟩
              -- Apply IH at length `(u2 :: rest'').length = p.length - 2 < k`!
              have hlen2 : (u2 :: rest'').length < k := by simp only [List.length_cons] at hlen ⊢; omega
              have hj2 : j2 < (u2 :: rest'').length := by simp only [List.length_cons] at hj ⊢; omega
              have hrec := ih (u2 :: rest'').length hlen2 X' (!side) hM' hX' (u2 :: rest'')
                (Nat.le_refl _) hwalk2 hnd2 hends2 j2 hj2
              -- Relate `X'.deg z` back to `X.deg z` for `z = (u2 :: rest'')[j2]`!
              let z := (u2 :: rest'')[j2]'hj2
              have hz_mem : z ∈ u2 :: rest'' := List.getElem_mem hj2
              have hz_ne_vX : z ≠ hX.vX := fun he => hvX_notin (he ▸ hz_mem)
              have hz_ne_u1 : z ≠ u1 := fun he => hu1_notin (he ▸ hz_mem)
              have hz_ne_xX : z ≠ hX.xX := by
                have hall_nex : ∀ (qs : List (Fin n)), IsCoreWalk X hX.xX qs → ∀ y, y ∈ qs → y ≠ hX.xX := by
                  intro qs; induction qs with
                  | nil => intro h; exact False.elim h
                  | cons a qs' ihq =>
                    intro hcw y hy
                    cases hy with
                    | head => exact coreWalk_head_ne hcw
                    | tail _ hy' =>
                      cases qs' with
                      | nil => cases hy'
                      | cons _ _ => exact ihq hcw.2.2 y hy'
                exact hall_nex (u2 :: rest'') hwalk.2.2.2.2 z hz_mem
              have hcard_xt_false : (X.delPair hX.vX u1).adj hX.xX t = false := by
                dsimp only [Graph.delPair]
                have hnot : ¬ ((hX.xX = hX.vX ∧ t = u1) ∨ (hX.xX = u1 ∧ t = hX.vX)) := by
                  rintro (⟨h1, _⟩ | ⟨h1, _⟩)
                  · have hvx' : hX.xX ≠ hX.vX := by intro h; have h1' := hX.xXvX_adj; rw [h, X.loopless] at h1'; cases h1'
                    exact hvx' h1
                  · exact hu1_nex h1.symm
                rw [ite_eq_right hnot]; exact hXxt_false
              have hz_deg_rel : X'.deg z = if z = t then X.deg z + 1 else X.deg z := by
                dsimp only [X']
                rw [Graph.deg_addPair _ hxt hcard_xt_false, X.deg_delPair hwalk.2.1 z]
                have hnot1 : ¬ (z = hX.vX ∨ z = u1) := by rintro (h | h); exact hz_ne_vX h; exact hz_ne_u1 h
                rw [ite_eq_right hnot1]
                by_cases hzt : z = t
                · rw [ite_eq_left (Or.inr hzt), ite_eq_left hzt]
                · have hnot2 : ¬ (z = hX.xX ∨ z = t) := by rintro (h | h); exact hz_ne_xX h; exact hzt h
                  rw [ite_eq_right hnot2, ite_eq_right hzt]
              -- Since `X.deg t = r ≥ 3`, `X'.deg z ∈ {r, r+1} ↔ X.deg z ∈ {r, r+1}` and `X'.deg z = 2 ↔ X.deg z = 2`!
              have hmod : (j2 + 2) % 2 = j2 % 2 := by omega
              change (if (j2 + 2) % 2 = 0 then (X.deg z = r ∨ X.deg z = r + 1) else X.deg z = 2)
              rw [hmod]
              by_cases hpar : j2 % 2 = 0
              · rw [ite_eq_left hpar] at hrec ⊢
                by_cases hzt : z = t
                · rw [hzt]; left; exact ht_deg
                · rw [ite_eq_right hzt] at hz_deg_rel; rw [← hz_deg_rel]; exact hrec
              · rw [ite_eq_right hpar] at hrec ⊢
                by_cases hzt : z = t
                · rw [ite_eq_left hzt] at hz_deg_rel
                  have hrec' : X'.deg z = 2 := hrec
                  rw [hzt, ht_deg] at hz_deg_rel
                  rw [hzt] at hrec'
                  have := hG.hr; omega
                · rw [ite_eq_right hzt] at hz_deg_rel; rw [← hz_deg_rel]; exact hrec

/-! ### Section 7: Three forced exchanges and the Main Theorem (`Ordinary.md` Prop. 1) -/

/-- Structural consequences of `path_parity_induction` on `G` and every rival `X`:
    1. Every vertex of `G` (hence every rival `X`) has degree in `{1, 2, r, r + 1}`.
    2. `C = G - x` has no adjacent degree-2 vertices (hence every rival `X` has no adjacent degree-2 vertices).
    3. Every core neighbor of an ordinary vertex in `G` has degree 2 (`H = C - B` is edgeless).
    4. There exists an unmarked ordinary vertex `i` of degree `r` in `G` (`i ≠ x`, `i ≠ v`, `G.deg i = r`). -/
theorem rival_structure {n : Nat} {G H : Graph n} {x v : Fin n} {r : Nat}
    (hG : HasIsolatedOrdinaryMark G x v r) (D : EdgeDeckEq G H) (hneq : ¬ Nonempty (Iso G H)) :
    (∀ w : Fin n, G.deg w = 1 ∨ G.deg w = 2 ∨ G.deg w = r ∨ G.deg w = r + 1) ∧
    (∀ a b : Fin n, G.adj a b = true → ¬ (G.deg a = 2 ∧ G.deg b = 2)) ∧
    (∀ a b : Fin n, a ≠ x → b ≠ x → G.adj a b = true → G.deg a = r → G.deg b = 2) ∧
    (∃ i : Fin n, i ≠ x ∧ i ≠ v ∧ G.deg i = r) := by
  have hvx : v ≠ x := by intro h; have h1 := hG.xv_adj; rw [h, G.loopless] at h1; cases h1
  let hG_self : RivalProps G x v r G := rivalProps_self hG
  have hG_side : MatchesSide G H G false := ⟨Iso.refl G⟩
  have hdeg_set : ∀ w : Fin n, G.deg w = 1 ∨ G.deg w = 2 ∨ G.deg w = r ∨ G.deg w = r + 1 := by
    intro w
    by_cases hwx : w = x
    · subst hwx; left; exact hG.x_deg
    · obtain ⟨p0, hp0w, hp0e⟩ := hG.core_conn v w hvx hwx
      obtain ⟨p, hpw, hpe, hpnd, _⟩ := coreWalk_to_simple p0 hp0w hp0e
      have hne_nil : 0 < p.length := by cases p with | nil => exact False.elim hpw | cons _ _ => simp
      have hlast_eq : p[p.length - 1]'(by omega) = w := by
        have hlm : ∀ (qs : List (Fin n)) (u0 : Fin n) (hpos : 0 < qs.length),
            walkEnds qs = some (u0, w) → qs[qs.length - 1]'(by omega) = w := by
          intro qs; induction qs with
          | nil => intro _ hpos; cases hpos
          | cons c cs ihq =>
            intro u0 hpos hwe
            cases cs with
            | nil =>
              simp only [walkEnds, Option.some.injEq, Prod.mk.injEq] at hwe
              simp [hwe.2]
            | cons c1 cs' =>
              simp only [walkEnds] at hwe
              cases h1 : walkEnds (c1 :: cs') with
              | none => rw [h1] at hwe; cases hwe
              | some pr =>
                rcases pr with ⟨p1, p2⟩
                rw [h1] at hwe; simp only [Option.some.injEq, Prod.mk.injEq] at hwe
                have hrec := ihq p1 (by simp) (by rw [h1, hwe.2])
                simpa using hrec
        exact hlm p v hne_nil hpe
      have hpar := path_parity_induction hG D hneq p.length G false hG_side hG_self p
        (Nat.le_refl _) hpw hpnd ⟨w, hpe⟩ (p.length - 1) (by omega)
      rw [hlast_eq] at hpar
      by_cases hev : (p.length - 1) % 2 = 0
      · rw [ite_eq_left hev] at hpar
        rcases hpar with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      · rw [ite_eq_right hev] at hpar; exact Or.inr (Or.inl hpar)
  -- Helper: adjacent core vertices have opposite parity along some simple core walk from `v`!
  have hedge_opp : ∀ a b : Fin n, a ≠ x → b ≠ x → G.adj a b = true →
      (G.deg a = 2 ∧ (G.deg b = r ∨ G.deg b = r + 1)) ∨
      ((G.deg a = r ∨ G.deg a = r + 1) ∧ G.deg b = 2) := by
    intro a b ha hb hab
    obtain ⟨p, hpw, hpnd, hcases⟩ := coreEdge_simple_path hG ha hb hab
    have hpair : ∀ (u1 u2 : Fin n) (pref : List (Fin n)),
        p = pref ++ [u1, u2] → walkEnds p = some (v, u2) →
        (G.deg u1 = 2 ∧ (G.deg u2 = r ∨ G.deg u2 = r + 1)) ∨
        ((G.deg u1 = r ∨ G.deg u1 = r + 1) ∧ G.deg u2 = 2) := by
      intro u1 u2 pref hp_eq hpe
      have hlen_p : p.length = pref.length + 2 := by rw [hp_eq]; simp
      have hj1 : pref.length < p.length := by omega
      have hj2 : pref.length + 1 < p.length := by omega
      have hg1 : p[pref.length]'hj1 = u1 := by subst hp_eq; simp
      have hg2 : p[pref.length + 1]'hj2 = u2 := by subst hp_eq; simp
      have h1 := path_parity_induction hG D hneq p.length G false hG_side hG_self p
        (Nat.le_refl _) hpw hpnd ⟨u2, hpe⟩ pref.length hj1
      have h2 := path_parity_induction hG D hneq p.length G false hG_side hG_self p
        (Nat.le_refl _) hpw hpnd ⟨u2, hpe⟩ (pref.length + 1) hj2
      rw [hg1] at h1; rw [hg2] at h2
      by_cases hev : pref.length % 2 = 0
      · have hodd : (pref.length + 1) % 2 ≠ 0 := by omega
        rw [ite_eq_left hev] at h1; rw [ite_eq_right hodd] at h2
        exact Or.inr ⟨h1, h2⟩
      · have hev2 : (pref.length + 1) % 2 = 0 := by omega
        rw [ite_eq_right hev] at h1; rw [ite_eq_left hev2] at h2
        exact Or.inl ⟨h1, h2⟩
    rcases hcases with ⟨hpe, pref, hpeq⟩ | ⟨hpe, pref, hpeq⟩
    · exact hpair a b pref hpeq hpe
    · rcases hpair b a pref hpeq hpe with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl ⟨h2, h1⟩
  have hno_adj_biv : ∀ a b : Fin n, G.adj a b = true → ¬ (G.deg a = 2 ∧ G.deg b = 2) := by
    intro a b hab ⟨ha2, hb2⟩
    have hax : a ≠ x := by intro h; subst h; rw [hG.x_deg] at ha2; omega
    have hbx : b ≠ x := by intro h; subst h; rw [hG.x_deg] at hb2; omega
    rcases hedge_opp a b hax hbx hab with ⟨_, hbr⟩ | ⟨har, _⟩
    · have := hG.hr; omega
    · have := hG.hr; omega
  have hord_nbr_biv : ∀ a b : Fin n, a ≠ x → b ≠ x → G.adj a b = true → G.deg a = r → G.deg b = 2 := by
    intro a b hax hbx hab har
    rcases hedge_opp a b hax hbx hab with ⟨ha2, _⟩ | ⟨_, hb2⟩
    · have := hG.hr; omega
    · exact hb2
  -- Existence of an unmarked ordinary vertex `i` of degree `r` in `G` via ONE `mark_transfer`!
  have hv_ge2 : 2 ≤ G.deg v := by have := hG.v_deg; have := hG.hr; omega
  obtain ⟨a0, ha0_ne, hva0⟩ := deg_ge_two_exists_other_nbr G (u := v) (a := x) hv_ge2
  have ha0_deg : G.deg a0 = 2 := hG.mark_nbrs_biv a0 ha0_ne hva0
  obtain ⟨s0, hs0_ne, ha0s0⟩ := deg_ge_two_exists_other_nbr G (u := a0) (a := v) (by omega)
  obtain ⟨t, hxt, htv, _, ht_deg, _, _, _, _, _, _⟩ :=
    mark_transfer hG D hneq hG_side hG_self ha0_ne hva0 hs0_ne ha0s0
  exact ⟨hdeg_set, hno_adj_biv, hord_nbr_biv, ⟨t, hxt.symm, htv, ht_deg⟩⟩

/-- Transfer `no adjacent degree-2 vertices` and `degrees in {1, 2, r, r + 1}` to ANY rival state `X`. -/
theorem rival_no_adj_biv {n : Nat} {G H X : Graph n} {x v : Fin n} {r : Nat}
    (hG : HasIsolatedOrdinaryMark G x v r) (D : EdgeDeckEq G H) (hneq : ¬ Nonempty (Iso G H))
    {side : Bool} (_hM : MatchesSide G H X side) (hX : RivalProps G x v r X) :
    (∀ w : Fin n, X.deg w = 1 ∨ X.deg w = 2 ∨ X.deg w = r ∨ X.deg w = r + 1) ∧
    (∀ a b : Fin n, X.adj a b = true → ¬ (X.deg a = 2 ∧ X.deg b = 2)) := by
  obtain ⟨hG_degs, hG_nobiv, _, _⟩ := rival_structure hG D hneq
  constructor
  · intro w
    by_cases h : X.deg w = 1 ∨ X.deg w = 2 ∨ X.deg w = r ∨ X.deg w = r + 1
    · exact h
    · exfalso
      have hpos : 0 < X.degCount (X.deg w) := by
        unfold Graph.degCount; rw [finCount_pos_iff]; exact ⟨w, by simp⟩
      rw [hX.degCount_eq (X.deg w)] at hpos
      obtain ⟨u, hu⟩ := (finCount_pos_iff _).mp hpos
      have hu_eq : G.deg u = X.deg w := of_decide_eq_true hu
      have := hG_degs u
      omega
  · intro a b hab ⟨ha2, hb2⟩
    -- Use `hX.core_iso : Iso (X.delPair hX.xX hX.vX) (G.delPair x v)`!
    have hax : a ≠ hX.xX := by intro h; subst h; rw [hX.xX_deg] at ha2; omega
    have hbx : b ≠ hX.xX := by intro h; subst h; rw [hX.xX_deg] at hb2; omega
    have hav : a ≠ hX.vX := by intro h; subst h; rw [hX.vX_deg] at ha2; have := hG.hr; omega
    have hbv : b ≠ hX.vX := by intro h; subst h; rw [hX.vX_deg] at hb2; have := hG.hr; omega
    have hab_c : (X.delPair hX.xX hX.vX).adj a b = true := by
      simp only [Graph.delPair]
      have hnot : ¬ ((a = hX.xX ∧ b = hX.vX) ∨ (a = hX.vX ∧ b = hX.xX)) := by
        rintro (⟨h1, _⟩ | ⟨h1, _⟩); exact hax h1; exact hav h1
      rw [ite_eq_right hnot]; exact hab
    have ha2_c : (X.delPair hX.xX hX.vX).deg a = 2 := by
      rw [X.deg_delPair hX.xXvX_adj a]
      have hnot : ¬ (a = hX.xX ∨ a = hX.vX) := by rintro (h | h); exact hax h; exact hav h
      rw [ite_eq_right hnot, ha2]
    have hb2_c : (X.delPair hX.xX hX.vX).deg b = 2 := by
      rw [X.deg_delPair hX.xXvX_adj b]
      have hnot : ¬ (b = hX.xX ∨ b = hX.vX) := by rintro (h | h); exact hbx h; exact hbv h
      rw [ite_eq_right hnot, hb2]
    obtain ⟨ψ⟩ := hX.core_iso
    let a' := ψ.toFun a
    let b' := ψ.toFun b
    have hab'_c : (G.delPair x v).adj a' b' = true := by rw [ψ.map_adj]; exact hab_c
    have ha'2_c : (G.delPair x v).deg a' = 2 := by rw [ψ.map_deg]; exact ha2_c
    have hb'2_c : (G.delPair x v).deg b' = 2 := by rw [ψ.map_deg]; exact hb2_c
    -- Lift back from `G - xv` to `G` (since `a', b' ∉ {x, v}` because `deg_{G-xv} x = 0`, `deg_{G-xv} v = r ≥ 3`)!
    have ha'_nex : a' ≠ x := by
      intro h; rw [h, G.deg_delPair hG.xv_adj x] at ha'2_c; simp [hG.x_deg] at ha'2_c
    have hb'_nex : b' ≠ x := by
      intro h; rw [h, G.deg_delPair hG.xv_adj x] at hb'2_c; simp [hG.x_deg] at hb'2_c
    have ha'_nev : a' ≠ v := by
      intro h; rw [h, G.deg_delPair hG.xv_adj v] at ha'2_c; simp [hG.v_deg] at ha'2_c; have := hG.hr; omega
    have hb'_nev : b' ≠ v := by
      intro h; rw [h, G.deg_delPair hG.xv_adj v] at hb'2_c; simp [hG.v_deg] at hb'2_c; have := hG.hr; omega
    have ha'2 : G.deg a' = 2 := by
      rw [G.deg_delPair hG.xv_adj a'] at ha'2_c
      have hnot : ¬ (a' = x ∨ a' = v) := by rintro (h | h); exact ha'_nex h; exact ha'_nev h
      rw [ite_eq_right hnot] at ha'2_c; exact ha'2_c
    have hb'2 : G.deg b' = 2 := by
      rw [G.deg_delPair hG.xv_adj b'] at hb'2_c
      have hnot : ¬ (b' = x ∨ b' = v) := by rintro (h | h); exact hb'_nex h; exact hb'_nev h
      rw [ite_eq_right hnot] at hb'2_c; exact hb'2_c
    have hab' : G.adj a' b' = true := by
      simp only [Graph.delPair] at hab'_c
      have hnot : ¬ ((a' = x ∧ b' = v) ∨ (a' = v ∧ b' = x)) := by
        rintro (⟨h1, _⟩ | ⟨h1, _⟩); exact ha'_nex h1; exact ha'_nev h1
      rw [ite_eq_right hnot] at hab'_c; exact hab'_c
    exact hG_nobiv a' b' hab' ⟨ha'2, hb'2⟩

/-- Forced Exchange Lemma (`Ordinary.md`, lines 25–30):
    In any rival state `X` (`MatchesSide G H X side`), if `i` is an unmarked degree-`r` vertex
    whose neighbors all have degree 2 (hence `X.adj i xX = false`), and `a` is a neighbor of `i`,
    then deleting `i a` forces the UNIQUE opposite repair `i xX`, flipping `side → !side`! -/
theorem forced_exchange {n : Nat} {G H X : Graph n} {x v : Fin n} {r : Nat}
    (hG : HasIsolatedOrdinaryMark G x v r) (D : EdgeDeckEq G H) (hneq : ¬ Nonempty (Iso G H))
    {side : Bool} (hM : MatchesSide G H X side) (hX : RivalProps G x v r X)
    {i a : Fin n} (hi_deg : X.deg i = r) (hi_adj_x : X.adj i hX.xX = false)
    (hi_nbrs : ∀ b : Fin n, X.adj i b = true → X.deg b = 2)
    (hia : X.adj i a = true) :
    let hix : i ≠ hX.xX := by intro h; subst h; rw [hX.xX_deg] at hi_deg; have := hG.hr; omega
    let X' := (X.delPair i a).addPair i hX.xX hix
    MatchesSide G H X' (!side) ∧
    X'.deg a = 1 ∧ X'.deg i = r ∧ X'.adj i a = false ∧
    (∀ b : Fin n, X'.adj i b = true → X'.deg b = 2) := by
  have hix : i ≠ hX.xX := by intro h; subst h; rw [hX.xX_deg] at hi_deg; have := hG.hr; omega
  have hia_ne : i ≠ a := by intro h; subst h; rw [X.loopless] at hia; cases hia
  have ha_deg : X.deg a = 2 := hi_nbrs a hia
  have ha_nex : a ≠ hX.xX := by intro h; subst h; rw [hX.xX_deg] at ha_deg; omega
  obtain ⟨p, q, hpq, hXpq_false, hnot_ia, hM'⟩ := opposite_repair D hneq hM hia
  let X' := (X.delPair i a).addPair p q hpq
  obtain ⟨hX'⟩ := rivalProps_of_matchesSide hG D hM'
  obtain ⟨hX'_degs, hX'_nobiv⟩ := rival_no_adj_biv hG D hneq hM' hX'
  have hcard_pq_false : (X.delPair i a).adj p q = false := by
    simp only [Graph.delPair]; rw [ite_eq_right hnot_ia]; exact hXpq_false
  have hcx : (X.delPair i a).deg hX.xX = 1 := by
    rw [X.deg_delPair hia hX.xX]
    have hnot : ¬ (hX.xX = i ∨ hX.xX = a) := by rintro (h | h); exact hix h.symm; exact ha_nex h.symm
    rw [ite_eq_right hnot, hX.xX_deg]
  have hca : (X.delPair i a).deg a = 1 := by
    rw [X.deg_delPair hia a]; simp [ha_deg]
  have hci : (X.delPair i a).deg i = r - 1 := by
    rw [X.deg_delPair hia i]; simp [hi_deg]
  -- Step 1: `{p, q}` MUST touch `hX.xX` or `a` (since `X'` has a unique leaf)
  have htouch_leaf : (hX.xX = p ∨ hX.xX = q) ∨ (a = p ∨ a = q) := by
    by_cases hx_in : hX.xX = p ∨ hX.xX = q
    · exact Or.inl hx_in
    · by_cases ha_in : a = p ∨ a = q
      · exact Or.inr ha_in
      · exfalso
        have hx1' : X'.deg hX.xX = 1 := by
          dsimp only [X']; rw [Graph.deg_addPair _ hpq hcard_pq_false, ite_eq_right hx_in, hcx]
        have ha1' : X'.deg a = 1 := by
          dsimp only [X']; rw [Graph.deg_addPair _ hpq hcard_pq_false, ite_eq_right ha_in, hca]
        exact ha_nex ((hX'.xX_unique a ha1').trans (hX'.xX_unique hX.xX hx1').symm)
  -- Step 2: `{p, q}` MUST touch `i` (case `r ≥ 4` vs case `r = 3`!)
  have hi_in : i = p ∨ i = q := by
    by_cases hin : i = p ∨ i = q
    · exact hin
    · exfalso
      have hi_deg' : X'.deg i = r - 1 := by
        dsimp only [X']; rw [Graph.deg_addPair _ hpq hcard_pq_false, ite_eq_right hin, hci]
      by_cases hr4 : 4 ≤ r
      · have h1 : X'.deg i = 1 ∨ X'.deg i = 2 ∨ X'.deg i = r ∨ X'.deg i = r + 1 := hX'_degs i
        omega
      · -- `r = 3`: `X'.deg i = 2`, and `i` has TWO other bivalent neighbors `b1 ≠ b2` besides `a`!
        have hr3 : r = 3 := by have := hG.hr; omega
        have hi2' : X'.deg i = 2 := by omega
        -- Find two distinct neighbors `b1, b2` of `i` in `X - ia` (since `(X - ia).deg i = 2`)
        have hci2 : (X.delPair i a).deg i = 2 := by omega
        obtain ⟨b1, hib1_c⟩ := deg_pos_exists_nbr (X.delPair i a) (u := i) (by omega)
        obtain ⟨b2, hb21, hib2_c⟩ := deg_ge_two_exists_other_nbr (X.delPair i a) (u := i) (a := b1) (by omega)
        -- Both `b1, b2` are distinct from `i, a, hX.xX` and have `(X - ia).deg = 2`!
        have hb_props : ∀ b : Fin n, (X.delPair i a).adj i b = true →
            b ≠ i ∧ b ≠ a ∧ b ≠ hX.xX ∧ (X.delPair i a).deg b = 2 ∧ X'.adj i b = true := by
          intro b hib_c
          have hbi : b ≠ i := by intro h; subst b; rw [(X.delPair i a).loopless] at hib_c; cases hib_c
          have hba : b ≠ a := by intro h; subst b; simp [Graph.delPair] at hib_c
          have hib : X.adj i b = true := by
            dsimp only [Graph.delPair] at hib_c
            have hnot : ¬ ((i = i ∧ b = a) ∨ (i = a ∧ b = i)) := by
              rintro (⟨_, h2⟩ | ⟨h1, _⟩); exact hba h2; exact hia_ne h1
            rw [ite_eq_right hnot] at hib_c; exact hib_c
          have hbx : b ≠ hX.xX := by intro h; subst h; rw [hi_adj_x] at hib; cases hib
          have hb2_c : (X.delPair i a).deg b = 2 := by
            rw [X.deg_delPair hia b]
            have hnot : ¬ (b = i ∨ b = a) := by rintro (h | h); exact hbi h; exact hba h
            rw [ite_eq_right hnot, hi_nbrs b hib]
          have hib' : X'.adj i b = true := by
            dsimp only [X', Graph.addPair]
            by_cases h1 : (i = p ∧ b = q) ∨ (i = q ∧ b = p)
            · rw [ite_eq_left h1]
            · rw [ite_eq_right h1]; exact hib_c
          exact ⟨hbi, hba, hbx, hb2_c, hib'⟩
        obtain ⟨_, hb1a, hb1x, hb1_c, hib1'⟩ := hb_props b1 hib1_c
        obtain ⟨_, hb2a, hb2x, hb2_c, hib2'⟩ := hb_props b2 hib2_c
        -- Since one of `{p, q}` is in `{hX.xX, a}` (disjoint from `{b1, b2}`), at least ONE of `b1, b2` is NOT in `{p, q}`!
        have hex_untouched : ¬ (b1 = p ∨ b1 = q) ∨ ¬ (b2 = p ∨ b2 = q) := by
          by_cases h1 : b1 = p ∨ b1 = q
          · right
            intro h2
            rcases htouch_leaf with (rfl | rfl) | (rfl | rfl)
            · rcases h1 with h1' | h1'
              · exact hb1x h1'
              · rcases h2 with h2' | h2'
                · exact hb2x h2'
                · exact hb21 (h2'.trans h1'.symm)
            · rcases h1 with h1' | h1'
              · rcases h2 with h2' | h2'
                · exact hb21 (h2'.trans h1'.symm)
                · exact hb2x h2'
              · exact hb1x h1'
            · rcases h1 with h1' | h1'
              · exact hb1a h1'
              · rcases h2 with h2' | h2'
                · exact hb2a h2'
                · exact hb21 (h2'.trans h1'.symm)
            · rcases h1 with h1' | h1'
              · rcases h2 with h2' | h2'
                · exact hb21 (h2'.trans h1'.symm)
                · exact hb2a h2'
              · exact hb1a h1'
          · exact Or.inl h1
        rcases hex_untouched with hb1_not | hb2_not
        · have hb1_2' : X'.deg b1 = 2 := by
            dsimp only [X']; rw [Graph.deg_addPair _ hpq hcard_pq_false, ite_eq_right hb1_not, hb1_c]
          exact hX'_nobiv i b1 hib1' ⟨hi2', hb1_2'⟩
        · have hb2_2' : X'.deg b2 = 2 := by
            dsimp only [X']; rw [Graph.deg_addPair _ hpq hcard_pq_false, ite_eq_right hb2_not, hb2_c]
          exact hX'_nobiv i b2 hib2' ⟨hi2', hb2_2'⟩
  -- Step 3: `{p, q}` contains `i` and contains `hX.xX` or `a`, and `{p, q} ≠ {i, a}`, so `{p, q} = {i, hX.xX}`!
  have hpair_eq : (p = i ∧ q = hX.xX) ∨ (p = hX.xX ∧ q = i) := by
    rcases hi_in with rfl | rfl
    · rcases htouch_leaf with (rfl | rfl) | (rfl | rfl)
      · exact False.elim (hix rfl)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact False.elim (hia_ne rfl)
      · exact False.elim (hnot_ia (Or.inl ⟨rfl, rfl⟩))
    · rcases htouch_leaf with (rfl | rfl) | (rfl | rfl)
      · exact Or.inr ⟨rfl, rfl⟩
      · exact False.elim (hix rfl)
      · exact False.elim (hnot_ia (Or.inr ⟨rfl, rfl⟩))
      · exact False.elim (hia_ne rfl)
  have hX'_eq : (X.delPair i a).addPair i hX.xX hix = X' := by
    dsimp only [X']
    rcases hpair_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Graph.addPair_comm _ _ _ hix
  have hcard_ix_false : (X.delPair i a).adj i hX.xX = false := by
    dsimp only [Graph.delPair]
    have hnot : ¬ ((i = i ∧ hX.xX = a) ∨ (i = a ∧ hX.xX = i)) := by
      rintro (⟨_, h2⟩ | ⟨h1, _⟩); exact ha_nex h2.symm; exact hia_ne h1
    rw [ite_eq_right hnot]; exact hi_adj_x
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hX'_eq]; exact hM'
  · rw [Graph.deg_addPair _ hix hcard_ix_false]
    have hnot : ¬ (a = i ∨ a = hX.xX) := by rintro (h | h); exact hia_ne h.symm; exact ha_nex h
    rw [ite_eq_right hnot, hca]
  · rw [Graph.deg_addPair _ hix hcard_ix_false, ite_eq_left (Or.inl rfl), hci]; have := hG.hr; omega
  · dsimp only [Graph.addPair, Graph.delPair]
    have hnot : ¬ ((i = i ∧ a = hX.xX) ∨ (i = hX.xX ∧ a = i)) := by
      rintro (⟨_, h2⟩ | ⟨h1, _⟩); exact ha_nex h2; exact hix h1
    rw [ite_eq_right hnot]; simp
  · intro b hib'
    rw [Graph.deg_addPair _ hix hcard_ix_false]
    by_cases hbx : b = hX.xX
    · subst hbx; rw [ite_eq_left (Or.inr rfl), hcx]
    · have hbi : b ≠ i := by
        intro h; subst b; rw [((X.delPair i a).addPair i hX.xX hix).loopless] at hib'; cases hib'
      have hba : b ≠ a := by
        intro h; subst b; dsimp only [Graph.addPair, Graph.delPair] at hib'
        have hnot1 : ¬ ((i = i ∧ a = hX.xX) ∨ (i = hX.xX ∧ a = i)) := by
          rintro (⟨_, h2⟩ | ⟨h1, _⟩); exact ha_nex h2; exact hix h1
        rw [ite_eq_right hnot1] at hib'; simp at hib'
      have hnot1 : ¬ (b = i ∨ b = hX.xX) := by rintro (h | h); exact hbi h; exact hbx h
      rw [ite_eq_right hnot1, X.deg_delPair hia b]
      have hnot2 : ¬ (b = i ∨ b = a) := by rintro (h | h); exact hbi h; exact hba h
      rw [ite_eq_right hnot2]
      have hib : X.adj i b = true := by
        dsimp only [Graph.addPair, Graph.delPair] at hib'
        have hnotA : ¬ ((i = i ∧ b = hX.xX) ∨ (i = hX.xX ∧ b = i)) := by
          rintro (⟨_, h2⟩ | ⟨h1, _⟩); exact hbx h2; exact hix h1
        have hnotB : ¬ ((i = i ∧ b = a) ∨ (i = a ∧ b = i)) := by
          rintro (⟨_, h2⟩ | ⟨h1, _⟩); exact hba h2; exact hia_ne h1
        rw [ite_eq_right hnotA, ite_eq_right hnotB] at hib'; exact hib'
      exact hi_nbrs b hib

/-- **MAIN THEOREM (Proposition 1 of `Ordinary.md`, full graph-level Lean 4.36.0 proof):**
    Let `C` be a finite connected simple graph of minimum degree at least 2, and let `G` be
    obtained from `C` by attaching a single leaf `x` at an ordinary vertex `v` (`deg_C(v) = r ≥ 3`)
    whose neighbors in `C` all have degree 2 (no independence of bivalents and no degree gap
    assumed). Then any simple graph `H` with the same unlabeled spanning edge deck as `G`
    is isomorphic to `G`. -/
theorem ordinary_isolated_mark_erc {n : Nat} {G H : Graph n} {x v : Fin n} {r : Nat}
    (hG : HasIsolatedOrdinaryMark G x v r) (D : EdgeDeckEq G H) :
    Nonempty (Iso G H) := by
  by_cases hiso : Nonempty (Iso G H)
  · exact hiso
  · exfalso
    obtain ⟨_, _, hord_nbr_biv, ⟨i, hix_ne, hiv_ne, hi_deg⟩⟩ := rival_structure hG D hiso
    -- `i` is not adjacent to `x` (since `v` is the unique neighbor of `x` and `i ≠ v`)
    have hi_adj_x : G.adj i x = false := by
      cases h : G.adj i x
      · rfl
      · exfalso
        have hxi : G.adj x i = true := by rw [G.symm]; exact h
        exact hiv_ne (deg_eq_one_unique_nbr G hG.x_deg hxi hG.xv_adj)
    have hi_nbrs_G : ∀ b : Fin n, G.adj i b = true → G.deg b = 2 := by
      intro b hib
      have hbx : b ≠ x := by intro h; subst h; rw [hi_adj_x] at hib; cases hib
      exact hord_nbr_biv i b hix_ne hbx hib hi_deg
    -- Pick TWO distinct neighbors `a ≠ b` of `i` in `G` (since `G.deg i = r ≥ 3 ≥ 2`)
    have hi_ge2 : 2 ≤ G.deg i := by have := hG.hr; omega
    obtain ⟨a, hia⟩ := deg_pos_exists_nbr G (u := i) (by omega)
    obtain ⟨b, hba, hib⟩ := deg_ge_two_exists_other_nbr G (u := i) (a := a) hi_ge2
    have hia_ne : i ≠ a := by intro h; subst h; rw [G.loopless] at hia; cases hia
    have hib_ne : i ≠ b := by intro h; subst h; rw [G.loopless] at hib; cases hib
    have hax : a ≠ x := by intro h; subst h; rw [hi_adj_x] at hia; cases hia
    have hbx : b ≠ x := by intro h; subst h; rw [hi_adj_x] at hib; cases hib
    -- === STEP 1: Delete `i a`, forced repair adds `i x` (false -> true) ===
    have hG_side : MatchesSide G H G false := ⟨Iso.refl G⟩
    let hG_rp : RivalProps G x v r G := rivalProps_self hG
    obtain ⟨hM1, ha1_deg, hi1_deg, hi1_adj_a, hi1_nbrs⟩ :=
      forced_exchange hG D hiso hG_side hG_rp hi_deg hi_adj_x hi_nbrs_G hia
    let X1 := (G.delPair i a).addPair i x hix_ne
    obtain ⟨hX1_rp⟩ := rivalProps_of_matchesSide hG D hM1
    have hX1_leaf : hX1_rp.xX = a := (hX1_rp.xX_unique a ha1_deg).symm
    have hi1_adj_xX : X1.adj i hX1_rp.xX = false := by rw [hX1_leaf]; exact hi1_adj_a
    have hi1_b : X1.adj i b = true := by
      dsimp only [X1, Graph.addPair, Graph.delPair]
      by_cases h1 : (i = i ∧ b = x) ∨ (i = x ∧ b = i)
      · rw [ite_eq_left h1]
      · rw [ite_eq_right h1]
        have h2 : ¬ ((i = i ∧ b = a) ∨ (i = a ∧ b = i)) := by
          rintro (⟨_, h2'⟩ | ⟨h1', _⟩); exact hba h2'; exact hia_ne h1'
        rw [ite_eq_right h2]; exact hib
    -- === STEP 2: Delete `i b`, forced repair adds `i a` (true -> false) ===
    obtain ⟨hM2, hb2_deg, hi2_deg, hi2_adj_b, hi2_nbrs⟩ :=
      forced_exchange hG D hiso hM1 hX1_rp hi1_deg hi1_adj_xX hi1_nbrs hi1_b
    let X2 := (X1.delPair i b).addPair i hX1_rp.xX (by rw [hX1_leaf]; exact hia_ne)
    have hX2_eq : X2 = (X1.delPair i b).addPair i a hia_ne := by
      ext u w; dsimp only [X2, Graph.addPair]; simp [hX1_leaf]
    have hM2' : MatchesSide G H ((X1.delPair i b).addPair i a hia_ne) false := by
      rw [← hX2_eq]; exact hM2
    obtain ⟨hX2_rp⟩ := rivalProps_of_matchesSide hG D hM2'
    have hX2_leaf : hX2_rp.xX = b := (hX2_rp.xX_unique b (by rw [← hX2_eq]; exact hb2_deg)).symm
    have hi2_adj_xX : ((X1.delPair i b).addPair i a hia_ne).adj i hX2_rp.xX = false := by
      rw [hX2_leaf, ← hX2_eq]; exact hi2_adj_b
    have hi2_x : ((X1.delPair i b).addPair i a hia_ne).adj i x = true := by
      dsimp only [Graph.addPair, Graph.delPair]
      by_cases h1 : (i = i ∧ x = a) ∨ (i = a ∧ x = i)
      · rw [ite_eq_left h1]
      · rw [ite_eq_right h1]
        have h2 : ¬ ((i = i ∧ x = b) ∨ (i = b ∧ x = i)) := by
          rintro (⟨_, h2'⟩ | ⟨h1', _⟩); exact hbx h2'.symm; exact hib_ne h1'
        rw [ite_eq_right h2]; dsimp only [X1, Graph.addPair]; simp
    -- === STEP 3: Delete `i x`, forced repair adds `i b` (false -> true) ===
    obtain ⟨hM3, _, _, _, _⟩ :=
      forced_exchange hG D hiso hM2' hX2_rp (by rw [← hX2_eq]; exact hi2_deg) hi2_adj_xX
        (by intro u hu; rw [← hX2_eq] at hu ⊢; exact hi2_nbrs u hu) hi2_x
    let X3 := (((X1.delPair i b).addPair i a hia_ne).delPair i x).addPair i hX2_rp.xX
      (by rw [hX2_leaf]; exact hib_ne)
    -- === EXACT LABELED RETURN: `X3 = G`! ===
    have hX3_eq_G : X3 = G := by
      ext u w
      dsimp only [X3, X1, Graph.addPair, Graph.delPair]
      rw [hX2_leaf]
      by_cases h_ib : (u = i ∧ w = b) ∨ (u = b ∧ w = i)
      · rw [ite_eq_left h_ib]
        rcases h_ib with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hib.symm
        · rw [G.symm]; exact hib.symm
      · rw [ite_eq_right h_ib]
        by_cases h_ix : (u = i ∧ w = x) ∨ (u = x ∧ w = i)
        · rw [ite_eq_left h_ix]
          rcases h_ix with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hi_adj_x.symm
          · rw [G.symm]; exact hi_adj_x.symm
        · rw [ite_eq_right h_ix]
          by_cases h_ia : (u = i ∧ w = a) ∨ (u = a ∧ w = i)
          · rw [ite_eq_left h_ia]
            rcases h_ia with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hia.symm
            · rw [G.symm]; exact hia.symm
          · rw [ite_eq_right h_ia, ite_eq_right h_ib, ite_eq_right h_ix, ite_eq_right h_ia]
    -- `MatchesSide G H X3 true` is `Nonempty (Iso X3 H)`, and `X3 = G` gives `Nonempty (Iso G H)`!
    have hGH : Nonempty (Iso G H) := by
      change Nonempty (Iso X3 H) at hM3
      rw [hX3_eq_G] at hM3
      exact hM3
    exact hiso hGH

/-! ### Non-vacuity witness: concrete 6-vertex graph (`K_{2,3}` plus one leaf at a degree-3 vertex) -/

/-- Concrete 6-vertex simple graph: leaf `0` attached to `1`; core `K_{2,3}` on `{1, 5}` × `{2, 3, 4}`. -/
def k23Leaf : Graph 6 where
  adj u v :=
    (u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 0) ||
    ((u.val == 1 || u.val == 5) && (v.val == 2 || v.val == 3 || v.val == 4)) ||
    ((v.val == 1 || v.val == 5) && (u.val == 2 || u.val == 3 || u.val == 4))
  symm u v := by
    revert u v; decide
  loopless u := by
    revert u; decide

/-- Machine-checked non-vacuity: `k23Leaf` satisfies every hypothesis of `HasIsolatedOrdinaryMark`,
    so `ordinary_isolated_mark_erc` applies nontrivially (and `k23Leaf` is edge-reconstructible). -/
theorem k23Leaf_satisfies_hypotheses : HasIsolatedOrdinaryMark k23Leaf ⟨0, by omega⟩ ⟨1, by omega⟩ 3 where
  hr := by omega
  x_deg := by decide
  xv_adj := by decide
  v_deg := by decide
  core_min_deg := by decide
  mark_nbrs_biv := by decide
  core_conn := by
    let v0 : Fin 6 := ⟨0, by omega⟩
    let v1 : Fin 6 := ⟨1, by omega⟩
    let v2 : Fin 6 := ⟨2, by omega⟩
    let v3 : Fin 6 := ⟨3, by omega⟩
    let v4 : Fin 6 := ⟨4, by omega⟩
    let v5 : Fin 6 := ⟨5, by omega⟩
    have h10 : v1 ≠ v0 := by decide
    have h20 : v2 ≠ v0 := by decide
    have h30 : v3 ≠ v0 := by decide
    have h40 : v4 ≠ v0 := by decide
    have h50 : v5 ≠ v0 := by decide
    have to1 : ∀ a : Fin 6, a ≠ v0 →
        ∃ p : List (Fin 6), IsCoreWalk k23Leaf v0 p ∧ walkEnds p = some (a, v1) := by
      intro a ha
      match a with
      | ⟨0, _⟩ => exact False.elim (ha rfl)
      | ⟨1, _⟩ => exact ⟨[v1], h10, rfl⟩
      | ⟨2, _⟩ => exact ⟨[v2, v1], ⟨h20, rfl, h10⟩, rfl⟩
      | ⟨3, _⟩ => exact ⟨[v3, v1], ⟨h30, rfl, h10⟩, rfl⟩
      | ⟨4, _⟩ => exact ⟨[v4, v1], ⟨h40, rfl, h10⟩, rfl⟩
      | ⟨5, _⟩ => exact ⟨[v5, v2, v1], ⟨h50, rfl, ⟨h20, rfl, h10⟩⟩, rfl⟩
    have from1 : ∀ b : Fin 6, b ≠ v0 →
        ∃ q : List (Fin 6), IsCoreWalk k23Leaf v0 q ∧ walkEnds q = some (v1, b) := by
      intro b hb
      match b with
      | ⟨0, _⟩ => exact False.elim (hb rfl)
      | ⟨1, _⟩ => exact ⟨[v1], h10, rfl⟩
      | ⟨2, _⟩ => exact ⟨[v1, v2], ⟨h10, rfl, h20⟩, rfl⟩
      | ⟨3, _⟩ => exact ⟨[v1, v3], ⟨h10, rfl, h30⟩, rfl⟩
      | ⟨4, _⟩ => exact ⟨[v1, v4], ⟨h10, rfl, h40⟩, rfl⟩
      | ⟨5, _⟩ => exact ⟨[v1, v2, v5], ⟨h10, rfl, ⟨h20, rfl, h50⟩⟩, rfl⟩
    have hglue : ∀ (p q : List (Fin 6)) (u0 w0 : Fin 6),
        IsCoreWalk k23Leaf v0 p → walkEnds p = some (u0, v1) →
        IsCoreWalk k23Leaf v0 q → walkEnds q = some (v1, w0) →
        ∃ pq : List (Fin 6), IsCoreWalk k23Leaf v0 pq ∧ walkEnds pq = some (u0, w0) := by
      intro p
      induction p with
      | nil => intro _ _ _ hp; exact False.elim hp
      | cons a rest ih =>
        intro q u0 w0 hp hpe hq hqe
        cases rest with
        | nil =>
          simp only [walkEnds, Option.some.injEq, Prod.mk.injEq] at hpe
          rcases hpe with ⟨h1, h2⟩
          rw [← h1, h2]
          exact ⟨q, hq, hqe⟩
        | cons b rest' =>
          simp only [walkEnds] at hpe
          cases hwe : walkEnds (b :: rest') with
          | none => rw [hwe] at hpe; cases hpe
          | some pr =>
            rcases pr with ⟨p1, p2⟩
            rw [hwe] at hpe; simp only [Option.some.injEq, Prod.mk.injEq] at hpe
            have hb1 : b = p1 := by
              cases rest' with
              | nil => simp only [walkEnds, Option.some.injEq, Prod.mk.injEq] at hwe; exact hwe.1
              | cons c cs =>
                simp only [walkEnds] at hwe
                cases h2 : walkEnds (c :: cs) with
                | none => rw [h2] at hwe; cases hwe
                | some pr2 => rcases pr2 with ⟨_, _⟩; rw [h2] at hwe; simp only [Option.some.injEq, Prod.mk.injEq] at hwe; exact hwe.1
            obtain ⟨pq', hpq'w, hpq'e⟩ := ih q b w0 hp.2.2 (by rw [hwe, hb1, hpe.2]) hq hqe
            cases pq' with
            | nil => exact False.elim hpq'w
            | cons z zs =>
              have hzb : z = b := by
                cases zs with
                | nil => simp only [walkEnds, Option.some.injEq, Prod.mk.injEq] at hpq'e; exact hpq'e.1
                | cons z1 zs' =>
                  simp only [walkEnds] at hpq'e
                  cases h2 : walkEnds (z1 :: zs') with
                  | none => rw [h2] at hpq'e; cases hpq'e
                  | some pr2 => rcases pr2 with ⟨_, _⟩; rw [h2] at hpq'e; simp only [Option.some.injEq, Prod.mk.injEq] at hpq'e; exact hpq'e.1
              subst hzb
              refine ⟨a :: z :: zs, ⟨hp.1, hp.2.1, hpq'w⟩, ?_⟩
              simp only [walkEnds, hpq'e, hpe.1]
    intro u w hu hw
    obtain ⟨p, hpw, hpe⟩ := to1 u hu
    obtain ⟨q, hqw, hqe⟩ := from1 w hw
    exact hglue p q u w hpw hpe hqw hqe

theorem k23Leaf_edge_reconstructible (H : Graph 6) (D : EdgeDeckEq k23Leaf H) :
    Nonempty (Iso k23Leaf H) :=
  ordinary_isolated_mark_erc k23Leaf_satisfies_hypotheses D

end OrdinaryIsolatedMark

#print axioms OrdinaryIsolatedMark.degCount_eq_of_edgeDeckEq
#print axioms OrdinaryIsolatedMark.ordinary_isolated_mark_erc
#print axioms OrdinaryIsolatedMark.k23Leaf_edge_reconstructible




