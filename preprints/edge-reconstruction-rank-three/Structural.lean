import Init

/-!
# Matched leaf cards, after identification of the cores

An inventory counts *types*, with multiplicities, in a list of distinct sites.
Only the orbit of the source deletion needs to have the same inventory.
The other deletion site and the type gained there are unrestricted.
The input to alignTwice consists of matched cards and inventories, with
none of the resulting swaps, order of sites or carrier cycles assumed.

Scope: the inventory-to-alignment step of section 3. The graph reduction
supplying the cards, the inventory and the common action is separate.
-/

namespace ERC.Inventory

variable {V L : Type}

/-- Replacing the rooted type at one site represents a leaf deletion. -/
def truncate [DecidableEq V] (X : V → L) (v : V) (s : L) : V → L :=
  fun i => if i = v then s else X i

/-- Permitted to have repeated labels, but the orbit list has distinct sites. -/
def SameCounts [DecidableEq L] (D : List V) (X Y : V → L) : Prop :=
  ∀ a : L, (D.map X).count a = (D.map Y).count a

def Swap (X Y : V → L) (v w : V) : Prop :=
  Y v = X w ∧ Y w = X v ∧ (∀ i, i ≠ v → i ≠ w → Y i = X i)

variable [DecidableEq V] [DecidableEq L]

/-- A matching representative may depend on both the site and the truncation. -/
def Matched (X : V → L) (orbit : V → List V) (pred : L → L → Prop)
    (Rival : (V → L) → Prop) : Prop :=
  ∀ (v : V) (s : L), pred (X v) s →
    ∃ (Y : V → L) (w : V) (r : L),
      Rival Y ∧ SameCounts (orbit v) X Y ∧ truncate X v s = truncate Y w r

/-- Strict loss and strict gain each identify a label and force orbit membership. -/
theorem lossGain (X : V → L) (D : List V) (v : V) (s a : L) (hd : D.Nodup) :
    ((D.map (truncate X v s)).count a < (D.map X).count a ↔
      v ∈ D ∧ X v = a ∧ s ≠ a) ∧
    ((D.map X).count a < (D.map (truncate X v s)).count a ↔
      v ∈ D ∧ X v ≠ a ∧ s = a) := by
  have away : ∀ E : List V, v ∉ E → E.map (truncate X v s) = E.map X := by
    intro E hv
    apply List.map_congr_left
    intro i hi
    have hne : i ≠ v := fun he => hv (he ▸ hi)
    exact if_neg hne
  by_cases hv : v ∈ D
  · have hp := List.perm_cons_erase hv
    rw [(hp.map X).count_eq a, (hp.map (truncate X v s)).count_eq a,
        List.map_cons, List.map_cons, away (D.erase v) hd.not_mem_erase,
        List.count_cons, List.count_cons]
    have atSite : truncate X v s v = s := if_pos rfl
    rw [atSite]
    by_cases hx : X v = a <;> by_cases hs : s = a <;> simp [hv, hx, hs]
  · rw [away D hv]
    simp [hv]

/-- One matched card. A return at the same site recovers the original
decoration. A return elsewhere forces a specific swap. -/
theorem alignOne (X Y : V → L) (D : List V) (v w : V) (s r : L)
    (hd : D.Nodup) (hv : v ∈ D) (counts : SameCounts D X Y)
    (cards : truncate X v s = truncate Y w r) (hs : X v ≠ s) :
    w ∈ D ∧ Y w = X v ∧ r = s ∧
      ((v = w ∧ Y = X) ∨ (v ≠ w ∧ Swap X Y v w)) := by
  have loss := (lossGain X D v s (X v) hd).1.mpr ⟨hv, rfl, Ne.symm hs⟩
  have gain := (lossGain X D v s s hd).2.mpr ⟨hv, hs, rfl⟩
  rw [cards, counts (X v)] at loss
  rw [cards, counts s] at gain
  obtain ⟨hw, hy, _⟩ := (lossGain Y D w r (X v) hd).1.mp loss
  obtain ⟨_, _, hr⟩ := (lossGain Y D w r s hd).2.mp gain
  refine ⟨hw, hy, hr, ?_⟩
  have unchanged : ∀ i, i ≠ v → i ≠ w → Y i = X i := by
    intro i hiv hiw
    simpa [truncate, hiv, hiw] using (congrFun cards i).symm
  by_cases he : v = w
  · left
    refine ⟨he, ?_⟩
    subst w
    funext i
    by_cases hi : i = v
    · exact hi.symm ▸ hy
    · exact unchanged i hi hi
  · right
    have hyv : Y v = s := by simpa [truncate, he] using (congrFun cards v).symm
    have hxw : X w = r := by simpa [truncate, Ne.symm he] using congrFun cards w
    exact ⟨he, hyv.trans (hxw.trans hr).symm, hy, unchanged⟩

/-- In an inequivalent rival a real truncation forces another site in the
same orbit already bearing that predecessor in X. -/
theorem alignRival (X : V → L) (orbit : V → List V) (pred : L → L → Prop)
    (Rival : (V → L) → Prop)
    (hd : ∀ v, (orbit v).Nodup) (hv : ∀ v, v ∈ orbit v)
    (hne : ∀ Y, Rival Y → Y ≠ X) (matched : Matched X orbit pred Rival)
    (v : V) (s : L) (hp : pred (X v) s) (hs : X v ≠ s) :
    ∃ (w : V) (Y : V → L), Rival Y ∧ w ∈ orbit v ∧
      w ≠ v ∧ X w = s ∧ Swap X Y v w := by
  obtain ⟨Y, w, r, hy, counts, cards⟩ := matched v s hp
  obtain ⟨hw, _, hr, h⟩ := alignOne X Y (orbit v) v w s r (hd v) (hv v) counts cards hs
  rcases h with ⟨_, hEq⟩ | ⟨hvw, hswap⟩
  · exact False.elim (hne Y hy hEq)
  · have hxw : X w = r := by simpa [truncate, Ne.symm hvw] using congrFun cards w
    exact ⟨w, Y, hy, hw, Ne.symm hvw, hxw.trans hr, hswap⟩

/-- The second card truncates the actual predecessor in X. These are the
two descriptions needed for the three-position cycle argument. -/
theorem alignTwice (X : V → L) (orbit : V → List V) (size : L → Nat)
    (pred : L → L → Prop) (Rival : (V → L) → Prop) (v : V)
    (hd : ∀ i, (orbit i).Nodup) (hv : ∀ i, i ∈ orbit i)
    (hne : ∀ Y, Rival Y → Y ≠ X)
    (drop : ∀ a b, pred a b → size a = size b + 1)
    (existsPred : ∀ a, 0 < size a → ∃ b, pred a b)
    (matched : Matched X orbit pred Rival) (hbig : 2 ≤ size (X v)) :
    ∃ (w u : V) (Y Z : V → L), Rival Y ∧ Rival Z ∧
      w ∈ orbit v ∧ u ∈ orbit w ∧ pred (X v) (X w) ∧ pred (X w) (X u) ∧
      X v ≠ X w ∧ X v ≠ X u ∧ X w ≠ X u ∧ Swap X Y v w ∧ Swap X Z w u := by
  obtain ⟨s, hs⟩ := existsPred (X v) (by omega)
  have ds := drop _ _ hs
  have neS : X v ≠ s := by intro h; rw [h] at ds; omega
  obtain ⟨w, Y, hy, hw, _, hws, hxy⟩ :=
    alignRival X orbit pred Rival hd hv hne matched v s hs neS
  subst s
  obtain ⟨r, hr⟩ := existsPred (X w) (by omega)
  have dr := drop _ _ hr
  have neR : X w ≠ r := by intro h; rw [h] at dr; omega
  obtain ⟨u, Z, hz, hu, _, hur, hxz⟩ :=
    alignRival X orbit pred Rival hd hv hne matched w r hr neR
  subst r
  have hvu : X v ≠ X u := by intro h; rw [h] at ds; omega
  exact ⟨w, u, Y, Z, hy, hz, hw, hu, hs, hr, neS, hvu, neR, hxy, hxz⟩

/-- A site in a singleton orbit has no positive-size decoration. -/
theorem fixedSite (X : V → L) (orbit : V → List V) (size : L → Nat)
    (pred : L → L → Prop) (Rival : (V → L) → Prop) (v : V)
    (hd : ∀ i, (orbit i).Nodup) (hv : ∀ i, i ∈ orbit i)
    (hne : ∀ Y, Rival Y → Y ≠ X)
    (drop : ∀ a b, pred a b → size a = size b + 1)
    (existsPred : ∀ a, 0 < size a → ∃ b, pred a b)
    (matched : Matched X orbit pred Rival) (fixed : ∀ w, w ∈ orbit v → w = v) :
    size (X v) = 0 := by
  by_cases h : 0 < size (X v)
  · obtain ⟨s, hs⟩ := existsPred _ h
    have ds := drop _ _ hs
    have neS : X v ≠ s := by intro he; rw [he] at ds; omega
    obtain ⟨w, _, _, hw, hne', _⟩ :=
      alignRival X orbit pred Rival hd hv hne matched v s hs neS
    exact False.elim (hne' (fixed w hw))
  · omega

omit [DecidableEq L] in
/-- The first swap preserves occupied sites whenever the source size is ≥ 2. -/
theorem sameMarks (X Y : V → L) (v w : V) (size : L → Nat)
    (swap : Swap X Y v w) (hbig : 2 ≤ size (X v))
    (drop : size (X v) = size (X w) + 1) :
    ∀ i, 0 < size (Y i) ↔ 0 < size (X i) := by
  intro i
  by_cases hi : i = v
  · rw [hi, swap.1]
    omega
  by_cases hj : i = w
  · rw [hj, swap.2.1]
    omega
  rw [swap.2.2 i hi hj]

/- An abstract three-site witness. This is a test of the hypotheses after
   reduction, with no claim of realizability by graphs of cycle rank three. -/
namespace Witness

def X (i : Fin 3) : Fin 3 := if i = 0 then 2 else if i = 1 then 1 else 0
def Y (i : Fin 3) : Fin 3 := if i = 0 then 1 else if i = 1 then 2 else 0
def Z (i : Fin 3) : Fin 3 := if i = 0 then 2 else if i = 1 then 0 else 1
def orbit (_ : Fin 3) : List (Fin 3) := [0, 1, 2]
def Rival (A : Fin 3 → Fin 3) : Prop := A = Y ∨ A = Z
def pred (a b : Fin 3) : Prop := a.val = b.val + 1

theorem matched : Matched X orbit pred Rival := by
  intro i s h
  rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with rfl | rfl | rfl
  · change 2 = s.val + 1 at h
    have hs : s = 1 := by omega
    subst s
    refine ⟨Y, 1, 1, Or.inl rfl, ?_, ?_⟩
    · unfold SameCounts
      decide
    · exact funext (by decide)
  · change 1 = s.val + 1 at h
    have hs : s = 0 := by omega
    subst s
    refine ⟨Z, 2, 0, Or.inr rfl, ?_, ?_⟩
    · unfold SameCounts
      decide
    · exact funext (by decide)
  · change 0 = s.val + 1 at h
    omega

theorem realized :
    ∃ (w u : Fin 3) (A B : Fin 3 → Fin 3), Rival A ∧ Rival B ∧
      X 0 ≠ X w ∧ X 0 ≠ X u ∧ X w ≠ X u ∧ Swap X A 0 w ∧ Swap X B w u := by
  have hne : ∀ A, Rival A → A ≠ X := by
    intro A h hEq
    rcases h with rfl | rfl
    · exact (show Y 0 ≠ X 0 by decide) (congrFun hEq 0)
    · exact (show Z 1 ≠ X 1 by decide) (congrFun hEq 1)
  obtain ⟨w, u, A, B, ha, hb, _, _, _, _, tail⟩ :=
    alignTwice X orbit Fin.val pred Rival 0 (by decide) (by decide) hne
      (fun _ _ h => h) (by unfold pred; decide) matched (by decide)
  exact ⟨w, u, A, B, ha, hb, tail⟩

end Witness

end ERC.Inventory

#print axioms ERC.Inventory.lossGain
#print axioms ERC.Inventory.alignOne
#print axioms ERC.Inventory.alignRival
#print axioms ERC.Inventory.alignTwice

#print axioms ERC.Inventory.fixedSite
#print axioms ERC.Inventory.sameMarks
#print axioms ERC.Inventory.Witness.realized



/-!
# Two descriptions of a decoration force a long cycle

`X` is the original labelling. Its labels at `v, w, u` are pairwise
different. Swapping first `v, w` gives `Y`, and swapping `w, u` in
the *original* gives `Z`. We orient the relabelling by `Z (g x) = Y x`.

The proof is local to the two swaps. Positions are finite, witnessed
by a covering list which may contain repetitions. Labels are arbitrary.
No group structure, linear order or finiteness of the labels is needed.
-/
namespace ERC.Cycle

variable {V : Type u₁} {L : Type u₂}

/-- The point reached after `n` steps from `v`. -/
def orbit (g : V → V) (v : V) : Nat → V
  | 0 => v
  | n + 1 => g (orbit g v n)

/-- Swapping two positions leaves all other values unchanged. -/
def Swap (X Y : V → L) (a b : V) : Prop :=
  Y a = X b ∧ Y b = X a ∧ ∀ x, x ≠ a → x ≠ b → Y x = X x

/-- The first positive return time of `v`. -/
def FirstReturn (g : V → V) (v : V) (p : Nat) : Prop :=
  0 < p ∧ orbit g v p = v ∧ ∀ k, 0 < k → orbit g v k = v → p ≤ k

/-- Every interior point of an arc has this common label in all three descriptions. -/
def Arc (X Y Z : V → L) (g : V → V) (v : V) (a b : Nat) (label : L) : Prop :=
  ∀ k, a < k → k < b →
    X (orbit g v k) = label ∧ Y (orbit g v k) = label ∧ Z (orbit g v k) = label

/-- The order and the three intervening words, up to the first return. -/
structure ThreePosition (X Y Z : V → L) (v w u : V) (g : V → V)
    (i j p : Nat) : Prop where
  pos : 0 < i
  first : i < j
  second : j < p
  at_u : orbit g v i = u
  at_w : orbit g v j = w
  period : FirstReturn g v p
  vu : Arc X Y Z g v 0 i (X w)
  uw : Arc X Y Z g v i j (X u)
  wv : Arc X Y Z g v j p (X v)
  outside : ∀ x, (∀ k, orbit g v k ≠ x) → X (g x) = X x

/-! ## Finite orbits -/

/-- A nonempty set of natural numbers has a least member. -/
private theorem least (P : Nat → Prop) (n : Nat) (hn : P n) :
    ∃ b, P b ∧ ∀ k, P k → b ≤ k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ k, k < n ∧ P k
    · obtain ⟨k, hlt, hk⟩ := h
      exact ih k hlt hk
    · exact ⟨n, hn, fun k hk => Nat.le_of_not_gt fun hlt => h ⟨k, hlt, hk⟩⟩

/-- Cancelling a common initial number of steps produces a return. -/
private theorem cancel_steps (g : V → V) (v : V)
    (hginj : ∀ a b, g a = g b → a = b) (a b : Nat) (hlt : a < b)
    (heq : orbit g v a = orbit g v b) : orbit g v (b - a) = v := by
  induction a generalizing b with
  | zero => exact heq.symm
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact ih b (Nat.lt_of_succ_lt_succ hlt) (hginj _ _ heq)

/-- Injectivity on a finite set forces a positive return within the covering bound. -/
theorem first_return (g : V → V) (v : V) (hginj : ∀ a b, g a = g b → a = b)
    (positions : List V) (cover : ∀ x, x ∈ positions) :
    ∃ p, FirstReturn g v p ∧ p ≤ positions.length := by
  have rep : ∃ k, k ≤ positions.length ∧ 0 < k ∧ orbit g v k = v := by
    apply Classical.byContradiction
    intro h
    have distinct : ((List.range (positions.length + 1)).map (orbit g v)).Nodup := by
      apply List.pairwise_map.mpr
      apply List.pairwise_lt_range.imp_of_mem
      intro a b _ hb hlt heq
      have upper := List.mem_range.mp hb
      exact h ⟨b - a, by omega, by omega, cancel_steps g v hginj a b hlt heq⟩
    have bound := distinct.length_le_of_subset (l₂ := positions) (fun {_} _ => cover _)
    rw [List.length_map, List.length_range] at bound
    omega
  obtain ⟨k, hk, hpos, heq⟩ := rep
  obtain ⟨p, ⟨hp, hret⟩, hmin⟩ :=
    least (fun i => 0 < i ∧ orbit g v i = v) k ⟨hpos, heq⟩
  exact ⟨p, ⟨hp, hret, fun i hi ei => hmin i ⟨hi, ei⟩⟩,
    Nat.le_trans (hmin k ⟨hpos, heq⟩) hk⟩

/-- Each point before the first return has a unique time in that range. -/
theorem FirstReturn.distinct {g : V → V} {v : V} {p : Nat}
    (hp : FirstReturn g v p) (hginj : ∀ a b, g a = g b → a = b)
    {a b : Nat} (hab : a < b) (hbp : b < p) :
    orbit g v a ≠ orbit g v b := by
  intro heq
  have h := hp.2.2 (b - a) (by omega) (cancel_steps g v hginj a b hab heq)
  omega

/-! ## Tracking a label to the next exceptional position -/

/-- Look for the first index after `a` where either label ceases to match.
The incoming label is still the old one, so this is a changed row.
Every intermediate row has equal incoming and outgoing labels. -/
private theorem next_change (Y Z : V → L) (g : V → V) (v : V)
    (hcarry : ∀ x, Z (g x) = Y x) (a p : Nat) (h : a < p) (label : L)
    (ha : Y (orbit g v a) = label) (hp : Y (orbit g v p) ≠ Z (orbit g v p)) :
    ∃ b, a < b ∧ b ≤ p ∧ Z (orbit g v b) = label ∧ Y (orbit g v b) ≠ label ∧
      ∀ k, a < k → k < b → Y (orbit g v k) = label ∧ Z (orbit g v k) = label := by
  let changed := fun i => ¬(Y (orbit g v i) = label ∧ Z (orbit g v i) = label)
  have hlast : changed p := fun he => hp (he.1.trans he.2.symm)
  obtain ⟨b, ⟨hab, hb⟩, hmin⟩ :=
    least (fun i => a < i ∧ changed i) p ⟨h, hlast⟩
  have before (k : Nat) (hk : a ≤ k) (hkb : k < b) : Y (orbit g v k) = label := by
    by_cases heq : a = k
    · exact heq ▸ ha
    · exact Classical.byContradiction fun hne =>
        Nat.not_le_of_gt hkb (hmin k ⟨by omega, fun e => hne e.1⟩)
  have incoming (k : Nat) (hk : a < k) (hkb : k ≤ b) : Z (orbit g v k) = label := by
    cases k with
    | zero => omega
    | succ n => exact (hcarry (orbit g v n)).trans (before n (by omega) (by omega))
  have hzin := incoming b hab (Nat.le_refl _)
  exact ⟨b, hab, hmin p ⟨h, hlast⟩, hzin, fun hy => hb ⟨hy, hzin⟩,
    fun k hk hkb => ⟨before k (by omega) hkb, incoming k hk (by omega)⟩⟩

/-- The three exceptional positions occur, in order, on a single cycle.
The stated period is minimal. The labels on the open arcs are respectively
`X w`, `X u` and `X v`, and `g` preserves `X` outside this cycle. -/
theorem three_position (X Y Z : V → L) (v w u : V) (g : V → V)
    (hginj : ∀ a b, g a = g b → a = b) (positions : List V)
    (cover : ∀ x, x ∈ positions)
    (hvw : X v ≠ X w) (hvu : X v ≠ X u) (hwu : X w ≠ X u)
    (hy : Swap X Y v w) (hz : Swap X Z w u)
    (hcarry : ∀ x, Z (g x) = Y x) :
    ∃ i j p, ThreePosition X Y Z v w u g i j p ∧ 3 ≤ p ∧ p ≤ positions.length := by
  have nvw : v ≠ w := fun e => hvw (congrArg X e)
  have nvu : v ≠ u := fun e => hvu (congrArg X e)
  have nwu : w ≠ u := fun e => hwu (congrArg X e)
  have zv := hz.2.2 v nvw nvu
  have yu := hy.2.2 u nvu.symm nwu.symm
  have hit (x : V) (label : L) (zin : Z x = label) (yout : Y x ≠ label) :
      (x = v ∧ X v = label) ∨ (x = u ∧ X w = label) ∨ (x = w ∧ X u = label) := by
    by_cases xv : x = v
    · subst x
      exact .inl ⟨rfl, zv.symm.trans zin⟩
    by_cases xu : x = u
    · subst x
      exact .inr (.inl ⟨rfl, hz.2.1.symm.trans zin⟩)
    by_cases xw : x = w
    · subst x
      exact .inr (.inr ⟨rfl, hz.1.symm.trans zin⟩)
    exact False.elim (yout ((hy.2.2 x xv xw).trans ((hz.2.2 x xw xu).symm.trans zin)))
  have arc (a b : Nat) (label : L)
      (mid : ∀ k, a < k → k < b → Y (orbit g v k) = label ∧ Z (orbit g v k) = label) :
      Arc X Y Z g v a b label := by
    intro k hk hb
    obtain ⟨yk, zk⟩ := mid k hk hb
    refine ⟨?_, yk, zk⟩
    by_cases hkv : orbit g v k = v
    · rw [hkv] at zk ⊢
      exact zv.symm.trans zk
    by_cases hkw : orbit g v k = w
    · rw [hkw] at yk zk
      exact False.elim (hvu ((hy.2.1.symm.trans yk).trans (zk.symm.trans hz.1)))
    exact (hy.2.2 _ hkv hkw).symm.trans yk
  obtain ⟨p, hp, bound⟩ := first_return g v hginj positions cover
  have last : Y (orbit g v p) ≠ Z (orbit g v p) := by
    rw [hp.2.1, hy.1, zv]
    exact hvw.symm
  -- The incoming labels at v, u, w are X v, X w, X u, respectively.
  obtain ⟨i, hi, hip, zi, yi, mi⟩ := next_change Y Z g v hcarry 0 p hp.1 (X w) hy.1 last
  have ui : orbit g v i = u := by
    rcases hit _ _ zi yi with h | h | h
    · exact False.elim (hvw h.2)
    · exact h.1
    · exact False.elim (hwu h.2.symm)
  have ilt : i < p := Nat.lt_of_le_of_ne hip fun e =>
    nvu ((hp.2.1.symm.trans (congrArg (orbit g v) e.symm)).trans ui)
  obtain ⟨j, hij, hjp, zj, yj, mj⟩ :=
    next_change Y Z g v hcarry i p ilt (X u) ((congrArg Y ui).trans yu) last
  have wj : orbit g v j = w := by
    rcases hit _ _ zj yj with h | h | h
    · exact False.elim (hvu h.2)
    · exact False.elim (hwu h.2)
    · exact h.1
  have jlt : j < p := Nat.lt_of_le_of_ne hjp fun e =>
    nvw ((hp.2.1.symm.trans (congrArg (orbit g v) e.symm)).trans wj)
  obtain ⟨k, hjk, hkp, zk, yk, mk⟩ :=
    next_change Y Z g v hcarry j p jlt (X v) ((congrArg Y wj).trans hy.2.1) last
  have vk : orbit g v k = v := by
    rcases hit _ _ zk yk with h | h | h
    · exact h.1
    · exact False.elim (hvw h.2.symm)
    · exact False.elim (hvu h.2.symm)
  have eqkp := Nat.le_antisymm hkp (hp.2.2 k (by omega) vk)
  subst k
  refine ⟨i, j, p, ⟨hi, hij, jlt, ui, wj, hp, arc _ _ _ mi, arc _ _ _ mj,
    arc _ _ _ mk, ?_⟩, by omega, bound⟩
  -- A point outside the cycle cannot be a predecessor of u or w.
  intro x out
  have avoid (a : Nat) (ha : 0 < a) : orbit g v a ≠ g x := by
    cases a with
    | zero => omega
    | succ n => exact fun e => out n (hginj _ _ e)
  have xw : x ≠ w := fun e => out j (wj.trans e.symm)
  have gxw : g x ≠ w := fun e => avoid j (by omega) (wj.trans e.symm)
  have gxu : g x ≠ u := fun e => avoid i hi (ui.trans e.symm)
  exact (hz.2.2 _ gxw gxu).symm.trans ((hcarry x).trans (hy.2.2 _ (out 0).symm xw))

/-! ## Consequences -/

variable {X Y Z : V → L} {v w u : V} {g : V → V} {i j p : Nat}

/-- Even a local order dividing two at `v` is impossible. -/
theorem ThreePosition.not_two_steps (h : ThreePosition X Y Z v w u g i j p) :
    g (g v) ≠ v := by
  intro heq
  have bound := h.period.2.2 2 (by decide) heq
  have hi := h.pos
  have hij := h.first
  have hjp := h.second
  omega

/-- Under a return after three steps, every arc has length one. -/
theorem ThreePosition.of_three_steps (h : ThreePosition X Y Z v w u g i j p)
    (h3 : g (g (g v)) = v) : g v = u ∧ g u = w ∧ g w = v := by
  have bound := h.period.2.2 3 (by decide) h3
  have hi := h.pos
  have hij := h.first
  have hjp := h.second
  have ei : i = 1 := by omega
  have ej : j = 2 := by omega
  have a : g v = u := (congrArg (orbit g v) ei.symm).trans h.at_u
  have b : g (g v) = w := (congrArg (orbit g v) ej.symm).trans h.at_w
  exact ⟨a, (congrArg g a.symm).trans b, (congrArg g b.symm).trans h3⟩

/-- No injective action of exponent dividing two at `v` can match these swaps. -/
theorem exclude_two_steps (X Y Z : V → L) (v w u : V) (g : V → V)
    (hginj : ∀ a b, g a = g b → a = b) (positions : List V)
    (cover : ∀ x, x ∈ positions)
    (hvw : X v ≠ X w) (hvu : X v ≠ X u) (hwu : X w ≠ X u)
    (hy : Swap X Y v w) (hz : Swap X Z w u) (h2 : g (g v) = v) :
    ¬ (∀ x, Z (g x) = Y x) := by
  intro hcarry
  obtain ⟨_, _, _, h, _⟩ :=
    three_position X Y Z v w u g hginj positions cover hvw hvu hwu hy hz hcarry
  exact h.not_two_steps h2

/-! ## Sharpness

Take the rotation 0 → 1 → 2 → 0. In order of position the words
are `X = 012`, `Y = 210` and `Z = 021`. This tests the orientation
of the transport equation and realizes the minimum possible length.
-/
private def rot (x : Fin 3) : Fin 3 := x + 1
private def swap02 (x : Fin 3) : Fin 3 := if x = 0 then 2 else if x = 2 then 0 else 1
private def swap21 (x : Fin 3) : Fin 3 := if x = 2 then 1 else if x = 1 then 2 else 0

example : ThreePosition id swap02 swap21 0 2 1 rot 1 2 3 := by
  obtain ⟨i, j, p, h, hlo, hhi⟩ := three_position id swap02 swap21 0 2 1 rot
    (by decide) [0, 1, 2] (by decide) (by decide) (by decide) (by decide)
    (by unfold Swap; decide) (by unfold Swap; decide) (by decide)
  change p ≤ 3 at hhi
  have hi := h.pos
  have hij := h.first
  have hjp := h.second
  have ei : i = 1 := by omega
  have ej : j = 2 := by omega
  have ep : p = 3 := by omega
  exact ei ▸ ej ▸ ep ▸ h

#print axioms first_return
#print axioms FirstReturn.distinct
#print axioms three_position
#print axioms ThreePosition.not_two_steps
#print axioms ThreePosition.of_three_steps
#print axioms exclude_two_steps

end ERC.Cycle

namespace ERC

variable {V L : Type} [DecidableEq V] [DecidableEq L]

/-- Composition of the two steps. The transport premise relates two
descriptions of a common rival. No cycle or swap is supplied as input. -/
theorem forcedCycle (X : V → L) (orbit : V → List V) (size : L → Nat)
    (pred : L → L → Prop) (Rival : (V → L) → Prop) (v : V)
    (hd : ∀ i, (orbit i).Nodup) (hv : ∀ i, i ∈ orbit i)
    (hne : ∀ Y, Rival Y → Y ≠ X)
    (drop : ∀ a b, pred a b → size a = size b + 1)
    (existsPred : ∀ a, 0 < size a → ∃ b, pred a b)
    (matched : Inventory.Matched X orbit pred Rival) (hbig : 2 ≤ size (X v))
    (positions : List V) (cover : ∀ x, x ∈ positions)
    (rel : (V → V) → Prop)
    (transport : ∀ Y Z, Rival Y → Rival Z →
      ∃ g, rel g ∧ (∀ a b, g a = g b → a = b) ∧ ∀ x, Z (g x) = Y x) :
    ∃ w u Y Z g i j p, Rival Y ∧ Rival Z ∧ rel g ∧
      pred (X v) (X w) ∧ pred (X w) (X u) ∧
      Cycle.Swap X Y v w ∧ Cycle.Swap X Z w u ∧ (∀ x, Z (g x) = Y x) ∧
      Cycle.ThreePosition X Y Z v w u g i j p ∧ 3 ≤ p ∧ p ≤ positions.length ∧
      g (g v) ≠ v := by
  obtain ⟨w,u,Y,Z,hy,hz,_,_,hs,hr,hvw,hvu,hwu,hxy,hxz⟩ :=
    Inventory.alignTwice X orbit size pred Rival v hd hv hne drop existsPred matched hbig
  obtain ⟨g,hg,hinj,carry⟩ := transport Y Z hy hz
  obtain ⟨i,j,p,h,lo,up⟩ :=
    Cycle.three_position X Y Z v w u g hinj positions cover hvw hvu hwu hxy hxz carry
  exact ⟨w,u,Y,Z,g,i,j,p,hy,hz,hg,hs,hr,hxy,hxz,carry,h,lo,up,h.not_two_steps⟩

#print axioms forcedCycle
end ERC
