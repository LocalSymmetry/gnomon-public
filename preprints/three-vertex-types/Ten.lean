import Leaf
import Sharp

/-! Three specified cards identify the same tree for which every two fail. -/
open SimpleGraph Reconstruction Sharp
namespace Ten
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000
set_option synthInstance.maxSize 4096
abbrev H := Sharp.graph Sharp.p0
abbrev K (b : V) := put H 3 b

/-- On the central card no vertex is isolated, none has degree three,
and the middle of its five-vertex path sees two degree-two vertices. -/
abbrev central (T : SimpleGraph V) [DecidableRel T.Adj] (x : V) : Prop :=
  count T x = 3 ∧
  (∀ a, a ≠ x → 1 ≤ rest T x a ∧ rest T x a ≤ 2) ∧
  ∃ a, a ≠ x ∧ rest T x a = 2 ∧
    ∀ b, b ≠ x → T.Adj a b → rest T x b = 2

/-- On the card missing a degree-two vertex every leaf sees degree two. -/
abbrev middle (T : SimpleGraph V) [DecidableRel T.Adj] (x : V) : Prop :=
  count T x = 2 ∧ ∀ a b, a ≠ x → b ≠ x → rest T x a = 1 → T.Adj a b →
    rest T x b = 2

lemma transfer0 {T : SimpleGraph V} [DecidableRel T.Adj] {σ : Equiv.Perm V}
    (t : T.IsTree) (m : VMatch H T 0 σ) : central T (σ 0) := by
  obtain ⟨d,r⟩ := match_data trees.1 t m
  have base : central H 0 := by unfold central; decide +kernel
  obtain ⟨d0,u,⟨a,ha,e,n⟩⟩ := base
  refine ⟨d.symm.trans d0,?_,σ a,σ.injective.ne ha,(r a ha).symm.trans e,?_⟩
  · intro y hy
    obtain ⟨i,rfl⟩ := σ.surjective y
    have hi : i ≠ 0 := fun w => hy (congrArg σ w)
    rw [← r i hi]
    exact u i hi
  · intro y hy adj
    obtain ⟨i,rfl⟩ := σ.surjective y
    have hi : i ≠ 0 := fun w => hy (congrArg σ w)
    rw [← r i hi]
    exact n i hi ((m a i ha hi).mpr adj)

lemma transfer2 {T : SimpleGraph V} [DecidableRel T.Adj] {σ : Equiv.Perm V}
    (t : T.IsTree) (m : VMatch H T 2 σ) : middle T (σ 2) := by
  obtain ⟨d,r⟩ := match_data trees.1 t m
  have base : middle H 2 := by unfold middle; decide +kernel
  refine ⟨d.symm.trans base.1,?_⟩
  intro y z hy hz e adj
  obtain ⟨a,rfl⟩ := σ.surjective y
  obtain ⟨b,rfl⟩ := σ.surjective z
  have ha : a ≠ 2 := fun w => hy (congrArg σ w)
  have hb : b ≠ 2 := fun w => hz (congrArg σ w)
  rw [← r b hb]
  exact base.2 a b ha hb ((r a ha).trans e) ((m a b ha hb).mpr adj)

theorem tests : (∀ b : V, b ≠ 3 → (∃ i, central (K b) i) → b = 2 ∨ b = 5) ∧
    ¬ (∃ j, middle (K 5) j) := by
  constructor
  · unfold central
    decide +kernel
  · unfold middle
    decide +kernel

theorem three_suffice : Identifies H 3 0 2 := by
  have leaf : deg H 3 = 1 := by rw [← count_eq]; decide +kernel
  apply via_leaf trees.1 leaf
  rintro b hb t ⟨σ,m⟩ ⟨τ,n⟩
  rcases tests.1 b hb ⟨_,transfer0 t m⟩ with rfl|rfl
  · have same : put H 3 2 = H := original (by decide +kernel)
    rw [same]
    exact ⟨Iso.refl⟩
  exact (tests.2 ⟨_,transfer2 t n⟩).elim

theorem exact_three : H.IsTree ∧ Identifies H 3 0 2 ∧
    ∀ x y : V, ¬ Identifies H x y y := by
  refine ⟨trees.1,three_suffice,?_⟩
  intro x y h
  by_cases a : tag x ≠ 1 ∧ tag y ≠ 1
  · exact noIso noPairs.1 (h _ trees.2.1 ⟨matchOfCheck checks.1 a.1,
      matchOfCheck checks.1 a.2,matchOfCheck checks.1 a.2⟩)
  by_cases b : tag x ≠ 2 ∧ tag y ≠ 2
  · exact noIso noPairs.2.1 (h _ trees.2.2.1 ⟨matchOfCheck checks.2.1 b.1,
      matchOfCheck checks.2.1 b.2,matchOfCheck checks.2.1 b.2⟩)
  exact noIso noPairs.2.2 (h _ trees.2.2.2 ⟨matchOfCheck checks.2.2 (by omega),
    matchOfCheck checks.2.2 (by omega),matchOfCheck checks.2.2 (by omega)⟩)

end Ten
#print axioms Ten.tests
#print axioms Ten.three_suffice
#print axioms Ten.exact_three
