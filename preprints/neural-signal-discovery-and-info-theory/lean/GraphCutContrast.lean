/-
Copyright (c) 2026 Vör / Gnomon Project. All rights reserved.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Vor.Gnomon.EquivariantNullspace

/-!
# Graph Incidence, Zero-Sum Contrast Recoverability, and Cycle-Nullspace Correctors

Formalizes Theorems `EEG.1` and `EEG.2` from the Gnomon construction suite, together with the
general finite-dimensional dot-product adjoint duality lemma reused by `TargetErasureDistance`:
- `mem_range_adjoint_iff_ortho_ker`: General finite-dimensional Fredholm/adjoint duality for any
  linear operator `A : (V → ℝ) →ₗ[ℝ] (E → ℝ)` and its dot-product adjoint `Aᵀ`.
- `incidence` and `incidenceTranspose` with exact adjunction `incidence_adjunction`.
- `EEG.1`:
  - `range_transpose_zero_sum_on_ker` & `range_transpose_zero_sum_on_components` (forward)
  - `mem_range_transpose_iff_zero_on_ker` (exact converse)
  - `incidence_eq_zero_iff_const_on_components` (`B x = 0 ↔ x` constant on connected components)
  - `mem_range_transpose_iff_zero_sum_on_components` & `mem_range_transpose_iff_zero_sum_on_clopen`
- `EEG.2`:
  - `cycle_zero_cortical_leakage`: Cycle-space vectors `c ∈ ker Bᵀ` annihilate `B x` identically.
  - `equivariant_graph_corrector`: Combining `EEG.2` with `N.4` (`residual_invariance`).
-/

namespace Vor.Gnomon.GraphCutContrast

open scoped BigOperators

section GeneralAdjointDuality

/-- Coordinate expansion of a function on a finite type as a sum of `Pi.single` basis vectors. -/
lemma pi_eq_sum_single {V : Type*} [Fintype V] [DecidableEq V] (x : V → ℝ) :
    x = ∑ v : V, x v • Pi.single v (1 : ℝ) := by
  ext u
  simp [Finset.sum_apply, Pi.single_apply]

/-- Canonical dot-product adjoint of any linear map `A : (V → ℝ) →ₗ[ℝ] (E → ℝ)`. -/
def adjointOp {V E : Type*} [DecidableEq V] [Fintype E]
    (A : (V → ℝ) →ₗ[ℝ] (E → ℝ)) : (E → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun w v := ∑ e : E, w e * A (Pi.single v 1) e
  map_add' w₁ w₂ := by
    ext v
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r w := by
    ext v
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]

/-- Exact dot-product adjunction for `adjointOp A`. -/
theorem adjointOp_adjunction {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (A : (V → ℝ) →ₗ[ℝ] (E → ℝ)) (w : E → ℝ) (x : V → ℝ) :
    ∑ e : E, w e * A x e = ∑ v : V, adjointOp A w v * x v := by
  have hx : A x = ∑ v : V, x v • A (Pi.single v 1) := by
    conv_lhs => rw [pi_eq_sum_single x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [map_smul]
  calc
    ∑ e : E, w e * A x e
      = ∑ e : E, w e * ∑ v : V, x v * A (Pi.single v 1) e := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [hx, Finset.sum_apply]
          simp [Pi.smul_apply, smul_eq_mul]
    _ = ∑ e : E, ∑ v : V, w e * (x v * A (Pi.single v 1) e) := by
          refine Finset.sum_congr rfl fun e _ ↦ Finset.mul_sum ..
    _ = ∑ v : V, ∑ e : E, w e * (x v * A (Pi.single v 1) e) := Finset.sum_comm
    _ = ∑ v : V, (∑ e : E, w e * A (Pi.single v 1) e) * x v := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ ↦ by ring
    _ = ∑ v : V, adjointOp A w v * x v := rfl

/-- General finite-dimensional adjoint duality: for any `A` and any dot-product adjoint `Aᵀ`,
`ℓ ∈ range Aᵀ` if and only if `ℓ` is orthogonal to `ker A`. -/
theorem mem_range_adjoint_iff_ortho_ker {V E : Type*} [Fintype V] [Fintype E]
    (A : (V → ℝ) →ₗ[ℝ] (E → ℝ)) (AT : (E → ℝ) →ₗ[ℝ] (V → ℝ))
    (hadj : ∀ w x, ∑ e : E, w e * A x e = ∑ v : V, AT w v * x v)
    (ℓ : V → ℝ) :
    ℓ ∈ LinearMap.range AT ↔ ∀ x : V → ℝ, A x = 0 → ∑ v : V, ℓ v * x v = 0 := by
  classical
  constructor
  · rintro ⟨w, rfl⟩ x hx
    rw [← hadj w x, hx]
    simp
  · intro hℓ
    let f : (V → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ ∑ v : V, ℓ v * x v
        map_add' := fun x₁ x₂ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r x ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ by ring }
    have hker : LinearMap.ker A ≤ LinearMap.ker f := by
      intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      exact hℓ x hx
    let fQ : ((V → ℝ) ⧸ LinearMap.ker A) →ₗ[ℝ] ℝ :=
      Submodule.liftQ (LinearMap.ker A) f hker
    let uR : LinearMap.range A →ₗ[ℝ] ℝ :=
      fQ.comp A.quotKerEquivRange.symm.toLinearMap
    obtain ⟨W, hcomp⟩ := Submodule.exists_isCompl (LinearMap.range A)
    let proj : (E → ℝ) →ₗ[ℝ] LinearMap.range A :=
      Submodule.projectionOnto (LinearMap.range A) W hcomp
    let u : (E → ℝ) →ₗ[ℝ] ℝ := uR.comp proj
    have huA : ∀ x : V → ℝ, u (A x) = f x := by
      intro x
      have hproj : proj (A x) = ⟨A x, ⟨x, rfl⟩⟩ :=
        Submodule.projectionOnto_apply_left hcomp ⟨A x, ⟨x, rfl⟩⟩
      change uR (proj (A x)) = f x
      rw [hproj]
      have hmk : A.quotKerEquivRange (Submodule.Quotient.mk x) = ⟨A x, ⟨x, rfl⟩⟩ := rfl
      change fQ (A.quotKerEquivRange.symm ⟨A x, ⟨x, rfl⟩⟩) = f x
      rw [← hmk, LinearEquiv.symm_apply_apply]
      rfl
    let w : E → ℝ := fun e ↦ u (Pi.single e (1 : ℝ))
    have hu_eq : ∀ y : E → ℝ, u y = ∑ e : E, w e * y e := by
      intro y
      conv_lhs => rw [pi_eq_sum_single y]
      rw [map_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    refine ⟨w, ?_⟩
    ext v
    have hdot : ∑ u_v : V, AT w u_v * (Pi.single v (1 : ℝ) : V → ℝ) u_v =
        ∑ u_v : V, ℓ u_v * (Pi.single v (1 : ℝ) : V → ℝ) u_v := by
      calc
        ∑ u_v : V, AT w u_v * (Pi.single v (1 : ℝ) : V → ℝ) u_v
          = ∑ e : E, w e * A (Pi.single v (1 : ℝ)) e := (hadj w (Pi.single v (1 : ℝ))).symm
        _ = u (A (Pi.single v (1 : ℝ))) := (hu_eq (A (Pi.single v (1 : ℝ)))).symm
        _ = f (Pi.single v (1 : ℝ)) := huA (Pi.single v (1 : ℝ))
        _ = ∑ u_v : V, ℓ u_v * (Pi.single v (1 : ℝ) : V → ℝ) u_v := rfl
    simpa [Pi.single_apply] using hdot

/-- Specialized duality for the canonical `adjointOp A`. -/
theorem mem_range_adjointOp_iff_ortho_ker {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (A : (V → ℝ) →ₗ[ℝ] (E → ℝ)) (ℓ : V → ℝ) :
    ℓ ∈ LinearMap.range (adjointOp A) ↔ ∀ x : V → ℝ, A x = 0 → ∑ v : V, ℓ v * x v = 0 :=
  mem_range_adjoint_iff_ortho_ker A (adjointOp A) (adjointOp_adjunction A) ℓ

end GeneralAdjointDuality

section GraphDefs

/-- Graph oriented incidence operator `B : (V → ℝ) →ₗ[ℝ] (E → ℝ)` given by
`(B x) e = x (src e) - x (dst e)`. -/
def incidence {V E : Type*} (src dst : E → V) : (V → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun x e := x (src e) - x (dst e)
  map_add' x₁ x₂ := by
    ext e
    simp only [Pi.add_apply]
    ring
  map_smul' r x := by
    ext e
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Adjoint / divergence operator `Bᵀ : (E → ℝ) →ₗ[ℝ] (V → ℝ)` of the graph incidence map. -/
def incidenceTranspose {V E : Type*} [DecidableEq V] [Fintype E]
    (src dst : E → V) : (E → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun w v := ∑ e : E, ((if src e = v then w e else 0) - (if dst e = v then w e else 0))
  map_add' w₁ w₂ := by
    ext v
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> ring
  map_smul' r w := by
    ext v
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> ring

/-- Undirected adjacency relation induced by edges `(src e, dst e)`. -/
def UndirectedAdj {V E : Type*} (src dst : E → V) (u v : V) : Prop :=
  ∃ e : E, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)

/-- Same-connected-component relation: reflexive-transitive closure of `UndirectedAdj`. -/
def SameComponent {V E : Type*} (src dst : E → V) (u v : V) : Prop :=
  Relation.ReflTransGen (UndirectedAdj src dst) u v

lemma undirectedAdj_symm {V E : Type*} (src dst : E → V) {u v : V}
    (h : UndirectedAdj src dst u v) : UndirectedAdj src dst v u := by
  rcases h with ⟨e, h1 | h2⟩
  · exact ⟨e, Or.inr h1⟩
  · exact ⟨e, Or.inl h2⟩

lemma sameComponent_refl {V E : Type*} (src dst : E → V) (u : V) :
    SameComponent src dst u u :=
  Relation.ReflTransGen.refl

lemma sameComponent_trans {V E : Type*} (src dst : E → V) {u v w : V}
    (h1 : SameComponent src dst u v) (h2 : SameComponent src dst v w) :
    SameComponent src dst u w :=
  Relation.ReflTransGen.trans h1 h2

lemma sameComponent_symm {V E : Type*} (src dst : E → V) {u v : V}
    (h : SameComponent src dst u v) : SameComponent src dst v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head (undirectedAdj_symm src dst hstep) ih

/-- `EEG.1` Kernel Characterization: `B x = 0` if and only if `x` is constant on every
connected component of the undirected edge graph. -/
theorem incidence_eq_zero_iff_const_on_components {V E : Type*} (src dst : E → V) (x : V → ℝ) :
    incidence src dst x = 0 ↔ ∀ u v : V, SameComponent src dst u v → x u = x v := by
  constructor
  · intro hx u v huv
    have hedge : ∀ e : E, x (src e) = x (dst e) := by
      intro e
      have he := congrFun hx e
      dsimp [incidence] at he
      linarith
    induction huv with
    | refl => rfl
    | tail _ hstep ih =>
      rcases hstep with ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ih.trans (hedge e)
      · exact ih.trans (hedge e).symm
  · intro hconst
    ext e
    dsimp [incidence]
    have h := hconst (src e) (dst e) (Relation.ReflTransGen.single ⟨e, Or.inl ⟨rfl, rfl⟩⟩)
    linarith

end GraphDefs

section GraphIncidence

/-- Exact adjunction `∑ e, w e * (B x e) = ∑ v, (Bᵀ w v) * x v`. -/
theorem incidence_adjunction {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src dst : E → V) (w : E → ℝ) (x : V → ℝ) :
    ∑ e : E, w e * incidence src dst x e = ∑ v : V, incidenceTranspose src dst w v * x v := by
  symm
  calc
    ∑ v : V, incidenceTranspose src dst w v * x v
      = ∑ v : V, ∑ e : E,
          ((if src e = v then w e * x v else 0) - (if dst e = v then w e * x v else 0)) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          dsimp [incidenceTranspose]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          split_ifs <;> ring
    _ = ∑ e : E, ∑ v : V,
          ((if src e = v then w e * x v else 0) - (if dst e = v then w e * x v else 0)) :=
          Finset.sum_comm
    _ = ∑ e : E, (w e * x (src e) - w e * x (dst e)) := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
          simp
    _ = ∑ e : E, w e * incidence src dst x e := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          dsimp [incidence]
          ring

open Classical in
/-- Connected component of vertex `v₀` as a `Finset V`. -/
noncomputable def connectedComp {V E : Type*} [Fintype V] (src dst : E → V) (v₀ : V) : Finset V :=
  Finset.univ.filter fun v ↦ SameComponent src dst v₀ v

lemma mem_connectedComp_iff {V E : Type*} [Fintype V] (src dst : E → V) (v₀ v : V) :
    v ∈ connectedComp src dst v₀ ↔ SameComponent src dst v₀ v := by
  simp [connectedComp]

lemma connectedComp_eq_of_mem {V E : Type*} [Fintype V] (src dst : E → V) {v₀ v : V}
    (hv : v ∈ connectedComp src dst v₀) :
    connectedComp src dst v = connectedComp src dst v₀ := by
  rw [mem_connectedComp_iff] at hv
  ext w
  simp only [mem_connectedComp_iff]
  exact ⟨fun h ↦ sameComponent_trans src dst hv h,
    fun h ↦ sameComponent_trans src dst (sameComponent_symm src dst hv) h⟩

lemma connectedComp_no_crossing_edges {V E : Type*} [Fintype V]
    (src dst : E → V) (v₀ : V) (e : E) :
    src e ∈ connectedComp src dst v₀ ↔ dst e ∈ connectedComp src dst v₀ := by
  simp only [mem_connectedComp_iff]
  constructor
  · intro h
    exact sameComponent_trans src dst h
      (Relation.ReflTransGen.single ⟨e, Or.inl ⟨rfl, rfl⟩⟩)
  · intro h
    exact sameComponent_trans src dst h
      (Relation.ReflTransGen.single ⟨e, Or.inr ⟨rfl, rfl⟩⟩)

/-- Theorem `EEG.1` (Forward, kernel form): every contrast `ℓ ∈ range Bᵀ` is orthogonal
to every locally constant function `x` with `B x = 0`. -/
theorem range_transpose_zero_sum_on_ker {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src dst : E → V) {ℓ : V → ℝ}
    (hℓ : ℓ ∈ LinearMap.range (incidenceTranspose src dst))
    (x : V → ℝ) (hx : incidence src dst x = 0) :
    ∑ v : V, ℓ v * x v = 0 := by
  rcases hℓ with ⟨w, rfl⟩
  rw [← incidence_adjunction src dst w x, hx]
  simp

/-- Theorem `EEG.1` (Forward, union-of-components form): every contrast `ℓ ∈ range Bᵀ`
sums to zero on every vertex subset `S` with no crossing edges (in particular, every
connected component). -/
theorem range_transpose_zero_sum_on_components {V E : Type*} [DecidableEq V] [Fintype E]
    (src dst : E → V) {ℓ : V → ℝ}
    (hℓ : ℓ ∈ LinearMap.range (incidenceTranspose src dst))
    (S : Finset V) (hS : ∀ e : E, src e ∈ S ↔ dst e ∈ S) :
    ∑ v ∈ S, ℓ v = 0 := by
  rcases hℓ with ⟨w, rfl⟩
  calc
    ∑ v ∈ S, incidenceTranspose src dst w v
      = ∑ v ∈ S, ∑ e : E,
          ((if src e = v then w e else 0) - (if dst e = v then w e else 0)) := rfl
    _ = ∑ e : E, ∑ v ∈ S,
          ((if src e = v then w e else 0) - (if dst e = v then w e else 0)) := Finset.sum_comm
    _ = ∑ e : E, ((if src e ∈ S then w e else 0) - (if dst e ∈ S then w e else 0)) := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    _ = 0 := by
          refine Finset.sum_eq_zero fun e _ ↦ ?_
          by_cases hs : src e ∈ S
          · have hd : dst e ∈ S := (hS e).mp hs
            simp [hs, hd]
          · have hd : dst e ∉ S := fun h ↦ hs ((hS e).mpr h)
            simp [hs, hd]

/-- Theorem `EEG.1` (Exact Converse, kernel form): `ℓ ∈ range Bᵀ` if and only if
`∑ v, ℓ v * x v = 0` for all `x` with `B x = 0`. -/
theorem mem_range_transpose_iff_zero_on_ker {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src dst : E → V) (ℓ : V → ℝ) :
    ℓ ∈ LinearMap.range (incidenceTranspose src dst) ↔
      ∀ x : V → ℝ, incidence src dst x = 0 → ∑ v : V, ℓ v * x v = 0 :=
  mem_range_adjoint_iff_ortho_ker (incidence src dst) (incidenceTranspose src dst)
    (incidence_adjunction src dst) ℓ

/-- Theorem `EEG.1` (Full Connected-Component Characterization):
A contrast `ℓ : V → ℝ` is recoverable from bipolar graph edge measurements (`ℓ ∈ range Bᵀ`)
if and only if `∑ v ∈ C, ℓ v = 0` for every connected component `C` of the graph. -/
theorem mem_range_transpose_iff_zero_sum_on_components {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] (src dst : E → V) (ℓ : V → ℝ) :
    ℓ ∈ LinearMap.range (incidenceTranspose src dst) ↔
      ∀ v₀ : V, ∑ v ∈ connectedComp src dst v₀, ℓ v = 0 := by
  constructor
  · intro hℓ v₀
    exact range_transpose_zero_sum_on_components src dst hℓ (connectedComp src dst v₀)
      (connectedComp_no_crossing_edges src dst v₀)
  · intro hcomp
    rw [mem_range_transpose_iff_zero_on_ker]
    intro x hx
    have hconst := (incidence_eq_zero_iff_const_on_components src dst x).mp hx
    have hpart :
        ∑ v : V, ℓ v * x v =
          ∑ C ∈ Finset.univ.image (connectedComp src dst),
            ∑ v ∈ Finset.univ.filter (fun v ↦ connectedComp src dst v = C), ℓ v * x v := by
      symm
      exact Finset.sum_fiberwise_of_maps_to
        (fun v _ ↦ Finset.mem_image_of_mem (connectedComp src dst) (Finset.mem_univ v))
        (fun v ↦ ℓ v * x v)
    rw [hpart]
    refine Finset.sum_eq_zero fun C hC ↦ ?_
    rcases Finset.mem_image.mp hC with ⟨v₀, _, rfl⟩
    have hfiber :
        Finset.univ.filter (fun v ↦ connectedComp src dst v = connectedComp src dst v₀) =
          connectedComp src dst v₀ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro heq
        rw [← heq, mem_connectedComp_iff]
        exact sameComponent_refl src dst v
      · intro hv
        exact connectedComp_eq_of_mem src dst hv
    rw [hfiber]
    have hval : ∑ v ∈ connectedComp src dst v₀, ℓ v * x v =
        (∑ v ∈ connectedComp src dst v₀, ℓ v) * x v₀ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [mem_connectedComp_iff] at hv
      rw [hconst v₀ v hv]
    rw [hval, hcomp v₀, zero_mul]

/-- Theorem `EEG.1` (Union-of-Components Characterization):
`ℓ ∈ range Bᵀ` if and only if `∑ v ∈ S, ℓ v = 0` for every vertex subset `S` with no
crossing edges. -/
theorem mem_range_transpose_iff_zero_sum_on_clopen {V E : Type*}
    [Finite V] [DecidableEq V] [Fintype E] (src dst : E → V) (ℓ : V → ℝ) :
    ℓ ∈ LinearMap.range (incidenceTranspose src dst) ↔
      ∀ S : Finset V, (∀ e : E, src e ∈ S ↔ dst e ∈ S) → ∑ v ∈ S, ℓ v = 0 := by
  have : Fintype V := Fintype.ofFinite V
  constructor
  · intro hℓ S hS
    exact range_transpose_zero_sum_on_components src dst hℓ S hS
  · intro hclopen
    rw [mem_range_transpose_iff_zero_sum_on_components]
    intro v₀
    exact hclopen (connectedComp src dst v₀) (connectedComp_no_crossing_edges src dst v₀)

/-- Theorem `EEG.2` (Cycle-Nullspace Zero Cortical Leakage):
Every vector `c ∈ ker Bᵀ` in the cycle space annihilates all cortical potentials `B x`,
so its inner product with noisy edge measurements `B x + ε` depends purely on the edge
artifact `ε`. -/
theorem cycle_zero_cortical_leakage {V E : Type*} [Finite V] [DecidableEq V] [Fintype E]
    (src dst : E → V)
    {c : E → ℝ} (hc : c ∈ LinearMap.ker (incidenceTranspose src dst))
    (x : V → ℝ) (ε : E → ℝ) :
    ∑ e : E, c e * (incidence src dst x e + ε e) = ∑ e : E, c e * ε e := by
  have : Fintype V := Fintype.ofFinite V
  have hBtc : incidenceTranspose src dst c = 0 := LinearMap.mem_ker.mp hc
  have hleak : ∑ e : E, c e * incidence src dst x e = 0 := by
    rw [incidence_adjunction src dst c x, hBtc]
    simp
  calc
    ∑ e : E, c e * (incidence src dst x e + ε e)
      = (∑ e : E, c e * incidence src dst x e) + (∑ e : E, c e * ε e) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
    _ = ∑ e : E, c e * ε e := by rw [hleak, zero_add]

/-- Theorem `EEG.2` + `N.4` (Equivariant Graph Corrector):
Given any linear unbiased contrast estimator `w0` (`Bᵀ w0 = ℓ`) and any cycle-space
feature map `C : (E → ℝ) →ₗ[ℝ] Z` satisfying `C ∘ B = 0`, EVERY nonlinear corrector
`g : Z → ℝ` yields exact cortical signal recovery `∑ v, ℓ v * x v` plus pure artifact error
independent of the cortical potential `x`. -/
theorem equivariant_graph_corrector {V E Z : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [AddCommGroup Z] [Module ℝ Z]
    (src dst : E → V)
    (ℓ : V → ℝ) (w0 : E → ℝ) (hw0 : incidenceTranspose src dst w0 = ℓ)
    (C : (E → ℝ) →ₗ[ℝ] Z) (hCB : C.comp (incidence src dst) = 0)
    (g : Z → ℝ) (x : V → ℝ) (ε : E → ℝ) :
    (∑ e : E, w0 e * (incidence src dst x e + ε e)) + g (C (incidence src dst x + ε)) =
      (∑ v : V, ℓ v * x v) + (∑ e : E, w0 e * ε e) + g (C ε) := by
  let w0Lin : (E → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ ∑ e : E, w0 e * y e
      map_add' := fun y₁ y₂ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r y ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ ↦ by ring }
  let ℓLin : (V → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ ∑ v : V, ℓ v * u v
      map_add' := fun u₁ u₂ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r u ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ by ring }
  have hcomp : w0Lin.comp (incidence src dst) = ℓLin := by
    apply LinearMap.ext
    intro u
    change ∑ e : E, w0 e * incidence src dst u e = ∑ v : V, ℓ v * u v
    rw [incidence_adjunction src dst w0 u, hw0]
  have hinv := EquivariantNullspace.residual_invariance
    (incidence src dst) ℓLin w0Lin C hcomp hCB g ε x
  have hcomm : incidence src dst x + ε = ε + incidence src dst x := add_comm _ _
  have hsum_comm : ∑ e : E, w0 e * (incidence src dst x e + ε e) =
      w0Lin (ε + incidence src dst x) := by
    change ∑ e : E, w0 e * (incidence src dst x e + ε e) =
      ∑ e : E, w0 e * (ε e + incidence src dst x e)
    refine Finset.sum_congr rfl fun e _ ↦ by ring
  rw [hcomm, hsum_comm, hinv]
  change (∑ e : E, w0 e * ε e) + g (C ε) + (∑ v : V, ℓ v * x v) =
    (∑ v : V, ℓ v * x v) + (∑ e : E, w0 e * ε e) + g (C ε)
  ring

end GraphIncidence

end Vor.Gnomon.GraphCutContrast
