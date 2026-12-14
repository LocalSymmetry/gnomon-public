import Leaf

/-! A two-card criterion for trees of arbitrary order. -/
open SimpleGraph
namespace Reconstruction
variable {V : Type} [Fintype V] {T G : SimpleGraph V} {c z : V}

theorem extend_if_subset {σ : Equiv.Perm V} (t : T.IsTree) (g : G.IsTree)
    (m : VMatch T G c σ) (sub : ∀ i, G.Adj (σ c) (σ i) → T.Adj c i) :
    Nonempty (T ≃g G) := by
  have both (i : V) : G.Adj (σ c) (σ i) ↔ T.Adj c i := by
    refine ⟨sub i, ?_⟩
    intro h
    by_contra hn
    have lt : deg G (σ c) < deg T c := by
      calc
        deg G (σ c) = ∑ j, bit G (σ c) (σ j) :=
          (Fintype.sum_equiv σ _ (bit G (σ c)) (fun _ => rfl)).symm
        _ < ∑ j, bit T c j := by
          apply Finset.sum_lt_sum
          · intro j _
            by_cases e : G.Adj (σ c) (σ j)
            · simp [bit,e,sub j e]
            · simp [bit,e]
          · exact ⟨i,Finset.mem_univ i,by simp [bit,h,hn]⟩
    exact (ne_of_lt lt) (tree_degree t g m).symm
  refine ⟨⟨σ,?_⟩⟩
  intro i j
  change G.Adj (σ i) (σ j) ↔ T.Adj i j
  by_cases hi : i = c
  · subst i; exact both j
  by_cases hj : j = c
  · subst j
    exact ⟨fun e => ((both i).mp e.symm).symm,fun e => ((both i).mpr e.symm).symm⟩
  exact (m i j hi hj).symm

/-- At the c-card all vertices outside the closed neighbourhood must be
leaves supported by vertices of degree at least three. A second leaf card
with no degree-two survivor rules out every new neighbour of c. -/
theorem radius_two (t : T.IsTree) (g : G.IsTree) (dc : 2 ≤ deg T c)
    (far : ∀ i, i ≠ c → ¬ T.Adj c i → deg T i = 1 ∧ ∀ j, T.Adj i j → 3 ≤ deg T j)
    (dz : deg T z = 1) (clean : ∀ a, a ≠ z → residual T z a ≠ 2)
    (mc : HasCard T G c) (mz : HasCard T G z) : Nonempty (T ≃g G) := by
  obtain ⟨σ,m⟩ := mc
  obtain ⟨τ,n⟩ := mz
  have cdeg := tree_degree t g m
  have zdeg : deg G (τ z) = 1 := (tree_degree t g n).symm.trans dz
  apply extend_if_subset t g m
  intro i e
  by_contra h
  have hi : i ≠ c := fun eq => e.ne (congrArg σ eq.symm)
  obtain ⟨one,support⟩ := far i hi h
  have two : deg G (σ i) = 2 := by
    have r := residual_eq m hi
    have a := vdegree T c i
    have b := vdegree G (σ c) (σ i)
    have no : ¬ T.Adj i c := fun q => h q.symm
    simp only [bit,if_neg no,if_pos e.symm] at a b
    omega
  have off : ¬ G.Adj (σ i) (τ z) := by
    intro link
    obtain ⟨j,hj⟩ := σ.surjective (τ z)
    have jc : j ≠ c := by
      rintro rfl
      rw [hj] at cdeg
      omega
    rw [← hj] at link zdeg
    have big := support j ((m i j hi jc).mpr link)
    have r := residual_eq m jc
    have a := vdegree T c j
    have b := vdegree G (σ c) (σ j)
    have bd : bit T j c ≤ 1 := by unfold bit; split <;> simp
    omega
  obtain ⟨a,ha⟩ := τ.surjective (σ i)
  have az : a ≠ z := by
    rintro rfl
    rw [ha] at zdeg
    omega
  apply clean a az
  rw [residual_eq n az,ha]
  have k := vdegree G (τ z) (σ i)
  simpa [bit,off,two] using k

theorem no_twos (t : T.IsTree) (g : G.IsTree) (dc : 2 ≤ deg T c)
    (far : ∀ i, i ≠ c → ¬ T.Adj c i → deg T i = 1)
    (avoid : ∀ i, deg T i ≠ 2)
    (dz : deg T z = 1) (high : ∀ j, T.Adj z j → 4 ≤ deg T j)
    (mc : HasCard T G c) (mz : HasCard T G z) : Nonempty (T ≃g G) := by
  classical
  apply radius_two t g dc _ dz _ mc mz
  · intro i hi h
    refine ⟨far i hi h, ?_⟩
    intro j e
    have distinct : j ≠ c := by rintro rfl; exact h e.symm
    have low : 0 < deg T j := by
      have pos := vdegree T i j
      simp [bit,e.symm] at pos
      omega
    have ne : deg T j ≠ 1 := by
      intro one
      obtain ⟨_,_,uj⟩ := degree_eq_one_iff_existsUnique_adj.mp ((deg_def T j).symm.trans one)
      obtain ⟨_,_,ui⟩ := degree_eq_one_iff_existsUnique_adj.mp
        ((deg_def T i).symm.trans (far i hi h))
      have closed (x y : V) (a : T.Adj x y) (hx : x = i ∨ x = j) : y = i ∨ y = j := by
        rcases hx with rfl | rfl
        · exact Or.inr ((ui y a).trans (ui j e).symm)
        · exact Or.inl ((uj y a).trans (uj i e.symm).symm)
      have stay {x y : V} (p : T.Walk x y) (hx : x = i ∨ x = j) : y = i ∨ y = j := by
        induction p with
        | nil => exact hx
        | cons a _ ih => exact ih (closed _ _ a hx)
      obtain ⟨p⟩ := t.connected i c
      exact (stay p (.inl rfl)).elim hi.symm distinct.symm
    have := avoid j
    omega
  · intro a _
    have r := vdegree T z a
    by_cases q : T.Adj a z
    · have := high a q.symm
      simp [bit,q] at r
      omega
    · have := avoid a
      simpa [bit,q] using (show residual T z a + bit T a z ≠ 2 by rw [r]; exact this)

end Reconstruction
#print axioms Reconstruction.extend_if_subset
#print axioms Reconstruction.radius_two
#print axioms Reconstruction.no_twos
