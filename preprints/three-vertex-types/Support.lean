import Radius

/-! A leaf card plus a deletion that misses its parent's degree class.
There is no assumption of equal energy. -/
open SimpleGraph
namespace Reconstruction
variable {V : Type} [Fintype V] {T G : SimpleGraph V} {x y z a c : V}

lemma at_leaf (one : deg T x = 1) (edge : T.Adj x a) (f : ℕ → ℕ) :
    around T x f = f (residual T x a) := by
  classical
  obtain ⟨_,_,uq⟩ := degree_eq_one_iff_existsUnique_adj.mp ((deg_def T x).symm.trans one)
  have e : ∀ v, T.Adj x v ↔ v = a :=
    fun v => ⟨fun h => (uq _ h).trans (uq _ edge).symm,fun q => q.symm ▸ edge⟩
  simp [around,e]

lemma adj_res (e : T.Adj x a) : residual T x a + 1 = deg T a := by
  simpa [bit,e.symm] using vdegree T x a

lemma tail_balance {σ : Equiv.Perm V} (t : T.IsTree) (g : G.IsTree)
    (m : VMatch T G x σ) (i : ℕ) :
    moment T (tailFn i) + around G (σ x) (atom i) =
      moment G (tailFn i) + around T x (atom i) := by
  rw [decompose T x _ _ (tail_step i), decompose G (σ x) _ _ (tail_step i),
    tree_degree t g m, obs_eq m]
  omega

/-- Every matching leaf deletion must restore the same residual degree
if another requested vertex has no neighbour of the parent's degree. -/
theorem forced_parent {τ : Equiv.Perm V} (t : T.IsTree) (g : G.IsTree)
    (one : deg T z = 1) (edge : T.Adj z a)
    (miss : ∀ v, T.Adj c v → deg T v ≠ deg T a)
    (mc : HasCard T G c) (mz : VMatch T G z τ)
    (q : G.Adj (τ z) y) : residual G (τ z) y = residual T z a := by
  obtain ⟨σ,m⟩ := mc
  have zero : around T c (atom (residual T z a)) = 0 := by
    unfold around
    apply Finset.sum_eq_zero
    intro v _
    by_cases h : T.Adj c v
    · have ne : residual T c v ≠ residual T z a := by
        have := miss v h
        have := adj_res h
        have := adj_res edge
        omega
      simp [h,atom,Ne.symm ne]
    · simp [h]
  have a1 := tail_balance t g m (residual T z a)
  have a2 := tail_balance t g mz (residual T z a)
  have leaf : deg G (τ z) = 1 := (tree_degree t g mz).symm.trans one
  by_contra ne
  rw [zero] at a1
  rw [at_leaf one edge,at_leaf leaf q] at a2
  simp [atom,Ne.symm ne] at a2
  omega

theorem matched_moments (t : T.IsTree) (g : G.IsTree)
    (one : deg T z = 1) (edge : T.Adj z a)
    (miss : ∀ v, T.Adj c v → deg T v ≠ deg T a)
    (mc : HasCard T G c) (mz : HasCard T G z) :
    energy T = energy G ∧ ∀ i, moment T (tailFn i) = moment G (tailFn i) := by
  classical
  obtain ⟨τ,m⟩ := mz
  have leaf : deg G (τ z) = 1 := (tree_degree t g m).symm.trans one
  obtain ⟨y,q,_⟩ := degree_eq_one_iff_existsUnique_adj.mp
    ((deg_def G (τ z)).symm.trans leaf)
  have same := forced_parent t g one edge miss mc m q
  have eq (f h : ℕ → ℕ) (step : ∀ n, f (n+1) = f n + h n) :
      moment T f = moment G f := by
    rw [decompose T z f h step,decompose G (τ z) f h step,tree_degree t g m,obs_eq m,
      at_leaf one edge,at_leaf leaf q,same]
  exact ⟨eq (fun d => d*d) (fun d => 2*d+1) (by intro; ring),
    fun i => eq _ _ (tail_step i)⟩

/-- Two leaf types with different support degrees determine the degree distribution. -/
theorem two_leaves {b : V} (t : T.IsTree) (g : G.IsTree)
    (hz : deg T z = 1) (za : T.Adj z a) (hc : deg T c = 1) (cb : T.Adj c b)
    (ne : deg T b ≠ deg T a) (mc : HasCard T G c) (mz : HasCard T G z) :
    energy T = energy G ∧ ∀ i, moment T (tailFn i) = moment G (tailFn i) := by
  classical
  apply matched_moments t g hz za _ mc mz
  obtain ⟨_,_,uq⟩ := degree_eq_one_iff_existsUnique_adj.mp ((deg_def T c).symm.trans hc)
  intro v e
  rw [(uq v e).trans (uq b cb).symm]
  exact ne

/-- No surviving vertex has the parent's original degree minus one.
The first card therefore singles out the parent once its degree is forced. -/
theorem unique_parent (t : T.IsTree) (g : G.IsTree)
    (one : deg T z = 1) (edge : T.Adj z a)
    (miss : ∀ v, T.Adj c v → deg T v ≠ deg T a)
    (gap : ∀ v, v ≠ z → deg T v + 1 ≠ deg T a)
    (mc : HasCard T G c) (mz : HasCard T G z) : Nonempty (T ≃g G) := by
  obtain ⟨τ,m⟩ := mz
  apply extend_if_subset t g m
  intro v q
  have vz : v ≠ z := fun e => q.ne (congrArg τ e.symm)
  have same := forced_parent t g one edge miss mc m q
  rw [← residual_eq m vz] at same
  by_contra h
  have no : ¬ T.Adj v z := fun e => h e.symm
  have d := vdegree T z v
  simp [bit,no] at d
  exact gap v vz (by rw [← d,same,adj_res edge])

/-- A different energy under one-sided support containment forces
every vertex to have a neighbour of the leaf parent's degree. -/
theorem dominates (t : T.IsTree) (g : G.IsTree) (incl : VSub T G)
    (ne : energy T ≠ energy G) (one : deg T z = 1) (edge : T.Adj z a) :
    ∀ c, ∃ v, T.Adj c v ∧ deg T v = deg T a := by
  intro c
  by_contra! h
  exact ne (matched_moments t g one edge h (incl c) (incl z)).1

/-- If membership in the neighbour set can be read from the residual
degree on a single card, equal degree distributions force this alignment. -/
theorem separated_card (t : T.IsTree) (g : G.IsTree)
    (sep : ∀ i j, i ≠ c → j ≠ c → residual T c i = residual T c j →
      T.Adj c i → T.Adj c j)
    (tails : ∀ k, moment T (tailFn k) = moment G (tailFn k))
    (mc : HasCard T G c) : Nonempty (T ≃g G) := by
  classical
  obtain ⟨σ,m⟩ := mc
  apply extend_if_subset t g m
  intro j e
  have jc : j ≠ c := fun q => e.ne (congrArg σ q.symm)
  by_contra bad
  let k := residual T c j
  have zero : around T c (atom k) = 0 := by
    unfold around
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : T.Adj c i
    · have ne : k ≠ residual T c i :=
        fun eq => bad (sep i j h.ne.symm jc eq.symm h)
      simp [h,atom,ne]
    · simp [h]
  have hit : 1 ≤ around G (σ c) (atom k) := by
    unfold around
    let f := fun v => if G.Adj (σ c) v then atom k (residual G (σ c) v) else 0
    have p : f (σ j) = 1 := by
      have eq : k = residual G (σ c) (σ j) := residual_eq m jc
      simp [f,e,atom,eq]
    calc
      1 = f (σ j) := p.symm
      _ ≤ ∑ v, f v := Finset.single_le_sum (f := f) (fun v _ => Nat.zero_le _) (Finset.mem_univ _)
  have d := tail_balance t g m k
  rw [zero,tails] at d
  omega

/-- An unconditional three-card theorem under local conditions on the target.
The third card may itself be a leaf card with a different support degree. -/
theorem separated_three {w : V} (t : T.IsTree)
    (one : deg T z = 1) (edge : T.Adj z a)
    (miss : ∀ v, T.Adj w v → deg T v ≠ deg T a)
    (sep : ∀ i j, i ≠ c → j ≠ c → residual T c i = residual T c j →
      T.Adj c i → T.Adj c j) : Identifies T c z w := by
  rintro G g ⟨mc,mz,mw⟩
  exact separated_card t g sep (matched_moments t g one edge miss mw mz).2 mc

end Reconstruction
#print axioms Reconstruction.forced_parent
#print axioms Reconstruction.matched_moments
#print axioms Reconstruction.two_leaves
#print axioms Reconstruction.unique_parent
#print axioms Reconstruction.dominates
#print axioms Reconstruction.separated_card
#print axioms Reconstruction.separated_three
