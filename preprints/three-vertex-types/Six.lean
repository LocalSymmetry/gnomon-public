import Statement

/-! The entire ambiguity for the six-vertex double star, against all trees. -/
open SimpleGraph Reconstruction
namespace ThreeTypes
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 12000

def toMoved : six → six := ![1,4,5,0,3,2]

theorem moved : Nonempty (spider ≃g put doubleStar 2 3) := by
  have inj : ∀ u v, toMoved u = toMoved v → u = v := by decide +kernel
  have ok : ∀ i j, (put doubleStar 2 3).Adj (toMoved i) (toMoved j) ↔
      spider.Adj i j := by decide +kernel
  exact ⟨⟨Equiv.ofBijective toMoved (Finite.injective_iff_bijective.mp inj),
    fun {i j} => ok i j⟩⟩

theorem only_two_sites : ∀ b : six, b ≠ 2 →
    (∃ i u v, count (put doubleStar 2 b) i = 3 ∧
      u ≠ i ∧ v ≠ i ∧ u ≠ v ∧ rest (put doubleStar 2 b) i u = 0 ∧
      rest (put doubleStar 2 b) i v = 0) → b = 0 ∨ b = 3 := by
  decide +kernel

theorem classify_double_star {G : SimpleGraph six} (g : G.IsTree)
    (leaf : HasCard doubleStar G 2) (centre : HasCard doubleStar G 0) :
    Nonempty (doubleStar ≃g G) ∨ Nonempty (spider ≃g G) := by
  have t := exception_real.1
  have d : deg doubleStar 2 = 1 := by rw [← count_eq]; decide +kernel
  obtain ⟨b,hb,⟨f⟩⟩ := leaf_completions t g d leaf
  obtain ⟨σ,m⟩ := centre.change f
  obtain ⟨e,h⟩ := match_data t (f.isTree_iff.mpr g) m
  have h₁ : rest doubleStar 0 2 = 0 := by decide +kernel
  have h₂ : rest doubleStar 0 3 = 0 := by decide +kernel
  have h₃ : count doubleStar 0 = 3 := by decide +kernel
  have r := only_two_sites b hb ⟨σ 0,σ 2,σ 3,e.symm.trans h₃,
    σ.injective.ne (by decide),σ.injective.ne (by decide),σ.injective.ne (by decide),
    (h 2 (by decide)).symm.trans h₁,(h 3 (by decide)).symm.trans h₂⟩
  rcases r with rfl|rfl
  · have eq : put doubleStar 2 0 = doubleStar := original (by decide +kernel)
    rw [eq] at f
    exact .inl ⟨f⟩
  · obtain ⟨q⟩ := moved
    exact .inr ⟨q.trans f⟩

theorem no_support_witness : ∀ x y z : six, ¬ Identifies doubleStar x y z := by
  intro x y z h
  exact exception_real.2.2.2 (h spider exception_real.2.1
    ⟨exception_cards x,exception_cards y,exception_cards z⟩)

theorem with_energy {G : SimpleGraph six} (g : G.IsTree)
    (leaf : HasCard doubleStar G 2) (centre : HasCard doubleStar G 0)
    (eq : energy doubleStar = energy G) : Nonempty (doubleStar ≃g G) := by
  rcases classify_double_star g leaf centre with q|q
  · exact q
  exact (no_equal_energy_exception eq ⟨⟨Iso.refl⟩,q⟩).elim

end ThreeTypes
#print axioms ThreeTypes.classify_double_star
#print axioms ThreeTypes.no_support_witness
#print axioms ThreeTypes.with_energy
