import VertexTree

/-! The completion step uses actual vertex cards of finite simple graphs.
A single matched leaf reduces the rival search to the remaining vertices. -/
open SimpleGraph
namespace Reconstruction
variable {V : Type} {T G K : SimpleGraph V} {x : V}

def HasCard (T G : SimpleGraph V) (x : V) := ∃ σ, VMatch T G x σ

def Three (T G : SimpleGraph V) (x y z : V) :=
  HasCard T G x ∧ HasCard T G y ∧ HasCard T G z

def Identifies (T : SimpleGraph V) (x y z : V) :=
  ∀ G : SimpleGraph V, G.IsTree → Three T G x y z → Nonempty (T ≃g G)

theorem HasCard.change (h : HasCard T G x) (f : K ≃g G) : HasCard T K x := by
  obtain ⟨σ,h⟩ := h
  refine ⟨σ.trans f.symm.toEquiv,?_⟩
  intro i j hi hj
  exact (h i j hi hj).trans f.symm.map_adj_iff.symm

def put (T : SimpleGraph V) (x b : V) : SimpleGraph V where
  Adj i j := (i ≠ x ∧ j ≠ x ∧ T.Adj i j) ∨
    (b ≠ x ∧ ((i=x ∧ j=b) ∨ (i=b ∧ j=x)))
  symm := by constructor; intro i j h; have s : T.Adj i j → T.Adj j i := Adj.symm; grind
  loopless := ⟨by intro i h; have r := T.loopless.irrefl i; grind⟩

theorem original {b : V} (h : ∀ i, T.Adj x i ↔ i = b) : put T x b = T := by
  have bx : b ≠ x := ((h b).mpr rfl).ne.symm
  ext i j
  have g : T.Adj i x ↔ i=b := ⟨fun q => (h i).mp q.symm,fun q => ((h i).mpr q).symm⟩
  change ((i ≠ x ∧ j ≠ x ∧ T.Adj i j) ∨
    (b ≠ x ∧ ((i=x ∧ j=b) ∨ (i=b ∧ j=x)))) ↔ _
  grind

instance [DecidableEq V] [DecidableRel T.Adj] (b : V) : DecidableRel (put T x b).Adj :=
  fun i j => inferInstanceAs (Decidable ((i ≠ x ∧ j ≠ x ∧ T.Adj i j) ∨
    (b ≠ x ∧ ((i=x ∧ j=b) ∨ (i=b ∧ j=x)))))

variable [Fintype V]

theorem tree_degree {σ : Equiv.Perm V} (t : T.IsTree) (g : G.IsTree)
    (h : VMatch T G x σ) : deg T x = deg G (σ x) :=
  deleted_eq (by have := mass_tree t; have := mass_tree g; omega) h

theorem leaf_completions (t : T.IsTree) (g : G.IsTree) (leaf : deg T x = 1)
    (h : HasCard T G x) : ∃ b, b ≠ x ∧ Nonempty (put T x b ≃g G) := by
  classical
  obtain ⟨σ,hm⟩ := h
  have one : G.degree (σ x) = 1 := by rw [← deg_def,← tree_degree t g hm,leaf]
  obtain ⟨y,hy,uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp one
  obtain ⟨b,rfl⟩ := σ.surjective y
  have bx : b ≠ x := fun e => hy.ne (congrArg σ e.symm)
  have h1 (i : V) : G.Adj (σ x) (σ i) ↔ i=b :=
    ⟨fun q => σ.injective (uniq _ q),fun e => e.symm ▸ hy⟩
  refine ⟨b,bx,⟨⟨σ,?_⟩⟩⟩
  intro i j
  change G.Adj (σ i) (σ j) ↔ (i ≠ x ∧ j ≠ x ∧ T.Adj i j) ∨
    (b ≠ x ∧ ((i=x ∧ j=b) ∨ (i=b ∧ j=x)))
  by_cases hi : i=x
  · subst i; simp [h1,bx,bx.symm]
  by_cases hj : j=x
  · subst j
    rw [show G.Adj (σ i) (σ x) ↔ G.Adj (σ x) (σ i) from ⟨Adj.symm,Adj.symm⟩]
    simp [h1,bx,bx.symm]
  simp [hi,hj,hm i j hi hj]

theorem via_leaf {y z : V} (t : T.IsTree) (leaf : deg T x = 1)
    (check : ∀ b, b ≠ x → (put T x b).IsTree → HasCard T (put T x b) y → HasCard T (put T x b) z →
      Nonempty (T ≃g put T x b)) : Identifies T x y z := by
  rintro G g ⟨m,n,p⟩
  obtain ⟨b,bx,⟨f⟩⟩ := leaf_completions t g leaf m
  obtain ⟨q⟩ := check b bx (f.isTree_iff.mpr g) (n.change f) (p.change f)
  exact ⟨q.trans f⟩

/-- A decidable presentation of the degree and the degree in a card. -/
def count (T : SimpleGraph V) [DecidableRel T.Adj] (a : V) :=
  ∑ i, if T.Adj a i then 1 else (0 : ℕ)

variable [DecidableEq V]

def rest (T : SimpleGraph V) [DecidableRel T.Adj] (x a : V) :=
  ∑ i, if i = x then 0 else if T.Adj a i then 1 else (0 : ℕ)


omit [DecidableEq V] in
lemma count_eq (T : SimpleGraph V) [DecidableRel T.Adj] (a : V) :
    count T a = deg T a := by
  unfold count deg bit
  apply Finset.sum_congr rfl
  intro i _
  by_cases p : T.Adj a i <;> simp [p]

lemma rest_eq (T : SimpleGraph V) [DecidableRel T.Adj] (x a : V) :
    rest T x a = residual T x a := by
  unfold rest residual bit
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i = x
  · simp [h]
  by_cases p : T.Adj a i <;> simp [p,h]

theorem match_data [DecidableRel T.Adj] [DecidableRel G.Adj] {σ : Equiv.Perm V}
    (t : T.IsTree) (g : G.IsTree) (h : VMatch T G x σ) :
    count T x = count G (σ x) ∧
    ∀ i, i ≠ x → rest T x i = rest G (σ x) (σ i) := by
  simp only [count_eq,rest_eq]
  exact ⟨tree_degree t g h,fun _ hi => residual_eq h hi⟩

end Reconstruction
#print axioms Reconstruction.leaf_completions
#print axioms Reconstruction.via_leaf
