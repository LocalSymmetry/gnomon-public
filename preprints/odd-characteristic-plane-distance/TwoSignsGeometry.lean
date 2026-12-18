import TwoSignsCore
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Zify

/-!
# Projective Plane `PG(2, K)`, Dual Codewords, Weighted Excess & Classical `(x, x^p)` Upper Bound

Layers 1 & 2 of the end-to-end formalization of `TwoSigns` Part A:
- Canonical `Point2 K` (`finrank = 1` subspaces of `Fin 3 → K`) and `Line2 K` (`finrank = 2`),
- Explicit `dot3` / `cross3` duality, join lines, meet points, and exact pencil cardinalities (`q + 1`),
- `IsDualCodeword w`, total sum zero, bisecant existence & `S = -S` closure for `d ≤ 2q - h`,
- Rescaled integer lifts `wt`, weighted excess `D ≥ 0`, `p ∣ D`, opposite-scale sum `D + D' = pd - 2(p-1)q - 2p`,
- Immediate prime-field lower bound (`q = p → 2p ≤ d`),
- Matching classical `(x, x^p)` graph dual codeword of exact weight `2q - (q - p) / (p - 1)`.
-/

namespace Gnomon.TwoSigns

open scoped BigOperators Classical

abbrev Vec3 (K : Type*) := Fin 3 → K

def dot3 {K : Type*} [CommRing K] (a b : Vec3 K) : K :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2

def cross3 {K : Type*} [CommRing K] (a b : Vec3 K) : Vec3 K :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

lemma dot3_comm {K : Type*} [CommRing K] (a b : Vec3 K) : dot3 a b = dot3 b a := by
  unfold dot3; ring

lemma dot3_add_right {K : Type*} [CommRing K] (a b c : Vec3 K) :
    dot3 a (b + c) = dot3 a b + dot3 a c := by
  unfold dot3; simp only [Pi.add_apply]; ring

lemma dot3_smul_right {K : Type*} [CommRing K] (a : Vec3 K) (c : K) (b : Vec3 K) :
    dot3 a (c • b) = c * dot3 a b := by
  unfold dot3; simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma dot3_smul_left {K : Type*} [CommRing K] (c : K) (a b : Vec3 K) :
    dot3 (c • a) b = c * dot3 a b := by
  rw [dot3_comm, dot3_smul_right, dot3_comm]

lemma dot3_cross3_left {K : Type*} [CommRing K] (a b : Vec3 K) :
    dot3 (cross3 a b) a = 0 := by
  unfold dot3 cross3; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

lemma dot3_cross3_right {K : Type*} [CommRing K] (a b : Vec3 K) :
    dot3 (cross3 a b) b = 0 := by
  unfold dot3 cross3; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

lemma cross3_self {K : Type*} [CommRing K] (a : Vec3 K) : cross3 a a = 0 := by
  ext i; fin_cases i <;> simp [cross3] <;> ring

lemma cross3_eq_zero_iff {K : Type*} [Field K] {a b : Vec3 K} (ha : a ≠ 0) :
    cross3 a b = 0 ↔ ∃ c : K, b = c • a := by
  constructor
  · intro h
    have h0 : a 1 * b 2 - a 2 * b 1 = 0 := by
      have := congrFun h 0; simpa [cross3] using this
    have h1 : a 2 * b 0 - a 0 * b 2 = 0 := by
      have := congrFun h 1; simpa [cross3] using this
    have h2 : a 0 * b 1 - a 1 * b 0 = 0 := by
      have := congrFun h 2; simpa [cross3] using this
    by_cases ha0 : a 0 ≠ 0
    · refine ⟨b 0 / a 0, ?_⟩
      ext i; fin_cases i
      · simp [Pi.smul_apply, smul_eq_mul]; field_simp [ha0]
      · simp [Pi.smul_apply, smul_eq_mul]; field_simp [ha0]; linear_combination h2
      · simp [Pi.smul_apply, smul_eq_mul]; field_simp [ha0]; linear_combination -h1
    · push Not at ha0
      by_cases ha1 : a 1 ≠ 0
      · refine ⟨b 1 / a 1, ?_⟩
        ext i; fin_cases i
        · simp [Pi.smul_apply, smul_eq_mul, ha0]
          have : a 1 * b 0 = 0 := by linear_combination -h2 + ha0 * b 1
          exact (mul_eq_zero.mp this).resolve_left ha1
        · simp [Pi.smul_apply, smul_eq_mul]; field_simp [ha1]
        · simp [Pi.smul_apply, smul_eq_mul]; field_simp [ha1]; linear_combination h0
      · push Not at ha1
        have ha2 : a 2 ≠ 0 := by
          intro ha2; apply ha; ext i; fin_cases i <;> assumption
        refine ⟨b 2 / a 2, ?_⟩
        ext i; fin_cases i
        · simp [Pi.smul_apply, smul_eq_mul, ha0]
          have : a 2 * b 0 = 0 := by linear_combination h1 + ha0 * b 2
          exact (mul_eq_zero.mp this).resolve_left ha2
        · simp [Pi.smul_apply, smul_eq_mul, ha1]
          have : a 2 * b 1 = 0 := by linear_combination -h0 + ha1 * b 2
          exact (mul_eq_zero.mp this).resolve_left ha2
        · simp [Pi.smul_apply, smul_eq_mul]; field_simp [ha2]
  · rintro ⟨c, rfl⟩
    ext i; fin_cases i <;> simp [cross3, Pi.smul_apply, smul_eq_mul] <;> ring

/-- Linear functional `x ↦ dot3 v x` on `Vec3 K`. -/
def dot3Lin {K : Type*} [CommRing K] (v : Vec3 K) : Vec3 K →ₗ[K] K where
  toFun := dot3 v
  map_add' := dot3_add_right v
  map_smul' c x := by simp [dot3_smul_right]

lemma dot3Lin_ne_zero {K : Type*} [Field K] {v : Vec3 K} (hv : v ≠ 0) :
    dot3Lin v ≠ 0 := by
  intro h
  apply hv
  ext i
  have h1 := congrArg (fun f : Vec3 K →ₗ[K] K => f (Pi.single i 1)) h
  fin_cases i <;> simpa [dot3Lin, dot3, Pi.single_apply] using h1

lemma finrank_ker_dot3Lin {K : Type*} [Field K] {v : Vec3 K} (hv : v ≠ 0) :
    Module.finrank K (LinearMap.ker (dot3Lin v)) = 2 := by
  have hrange : LinearMap.range (dot3Lin v) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hex : ∃ i : Fin 3, v i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv (funext hall)
    obtain ⟨i, hi⟩ := hex
    refine ⟨(y / v i) • Pi.single i 1, ?_⟩
    rw [map_smul, smul_eq_mul]
    have h1 : dot3Lin v (Pi.single i 1) = v i := by
      fin_cases i <;> simp [dot3Lin, dot3]
    rw [h1, div_mul_cancel₀ _ hi]
  have hsum := LinearMap.finrank_range_add_finrank_ker (dot3Lin v)
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hsum
  omega

/-- Points of `PG(2, K)`: 1-dimensional subspaces of `Fin 3 → K`. -/
abbrev Point2 (K : Type*) [Field K] := { P : Submodule K (Vec3 K) // Module.finrank K P = 1 }

/-- Lines of `PG(2, K)`: 2-dimensional subspaces of `Fin 3 → K`. -/
abbrev Line2 (K : Type*) [Field K] := { L : Submodule K (Vec3 K) // Module.finrank K L = 2 }

section PG2Basic

variable {K : Type*} [Field K]

noncomputable instance instFintypeSubmoduleVec3 [Fintype K] : Fintype (Submodule K (Vec3 K)) := by
  letI : Finite (Submodule K (Vec3 K)) :=
    Finite.of_injective (fun U : Submodule K (Vec3 K) => (U : Set (Vec3 K))) SetLike.coe_injective
  exact Fintype.ofFinite _

def mkPoint {v : Vec3 K} (hv : v ≠ 0) : Point2 K :=
  ⟨Submodule.span K {v}, finrank_span_singleton hv⟩

def mkLine {b : Vec3 K} (hb : b ≠ 0) : Line2 K :=
  ⟨LinearMap.ker (dot3Lin b), finrank_ker_dot3Lin hb⟩

lemma mkPoint_le_mkLine_iff {v b : Vec3 K} (hv : v ≠ 0) (hb : b ≠ 0) :
    (mkPoint hv).1 ≤ (mkLine hb).1 ↔ dot3 b v = 0 := by
  simp only [mkPoint, mkLine, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, dot3Lin,
    LinearMap.coe_mk, AddHom.coe_mk]

lemma mkPoint_eq_iff {u v : Vec3 K} (hu : u ≠ 0) (hv : v ≠ 0) :
    mkPoint hu = mkPoint hv ↔ ∃ c : K, c ≠ 0 ∧ v = c • u := by
  constructor
  · intro h
    have hmem : v ∈ Submodule.span K {u} := by
      have hvmem : v ∈ (mkPoint hv).1 := Submodule.subset_span (Set.mem_singleton v)
      rw [← h] at hvmem; exact hvmem
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, rfl⟩
    have hc : c ≠ 0 := fun h0 => hv (by simp [h0])
    exact ⟨c, hc, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    apply Subtype.ext
    simp only [mkPoint]
    exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc) u).symm

lemma mkLine_eq_iff {a b : Vec3 K} (ha : a ≠ 0) (hb : b ≠ 0) :
    mkLine ha = mkLine hb ↔ ∃ c : K, c ≠ 0 ∧ b = c • a := by
  constructor
  · intro h
    have hker : LinearMap.ker (dot3Lin a) = LinearMap.ker (dot3Lin b) := congrArg Subtype.val h
    have hcross : cross3 a b = 0 := by
      by_contra hne
      have he : ∀ i : Fin 3, cross3 a (Pi.single i 1) ∈ LinearMap.ker (dot3Lin a) := by
        intro i
        rw [LinearMap.mem_ker, dot3Lin, LinearMap.coe_mk, AddHom.coe_mk, dot3_comm, dot3_cross3_left]
      have hzero : ∀ i : Fin 3, dot3 b (cross3 a (Pi.single i 1)) = 0 := by
        intro i
        have hi := he i
        rw [hker] at hi
        simpa [dot3Lin] using hi
      apply hne
      ext i
      fin_cases i
      · have hi := hzero 0
        have : dot3 b (cross3 a (Pi.single 0 1)) = -(a 1 * b 2 - a 2 * b 1) := by
          unfold dot3 cross3; simp; ring
        rw [this] at hi
        simpa [cross3] using neg_eq_zero.mp hi
      · have hi := hzero 1
        have : dot3 b (cross3 a (Pi.single 1 1)) = -(a 2 * b 0 - a 0 * b 2) := by
          unfold dot3 cross3; simp; ring
        rw [this] at hi
        simpa [cross3] using neg_eq_zero.mp hi
      · have hi := hzero 2
        have : dot3 b (cross3 a (Pi.single 2 1)) = -(a 0 * b 1 - a 1 * b 0) := by
          unfold dot3 cross3; simp; ring
        rw [this] at hi
        simpa [cross3] using neg_eq_zero.mp hi
    obtain ⟨c, rfl⟩ := (cross3_eq_zero_iff ha).mp hcross
    exact ⟨c, fun h0 => hb (by simp [h0]), rfl⟩
  · rintro ⟨c, hc, rfl⟩
    apply Subtype.ext
    ext x
    simp only [mkLine, LinearMap.mem_ker, dot3Lin, LinearMap.coe_mk, AddHom.coe_mk, dot3_smul_left]
    exact (mul_eq_zero_iff_left hc).symm

lemma exists_rep_point (P : Point2 K) : ∃ (v : Vec3 K) (hv : v ≠ 0), P = mkPoint hv := by
  have hne : P.1 ≠ ⊥ := by
    intro h; have := P.2; rw [h, finrank_bot] at this; omega
  obtain ⟨v, hvP, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨v, hv0, Subtype.ext ?_⟩
  exact eq_span_singleton_of_mem_of_finrank_eq_one P.2 hvP hv0

noncomputable def repVec (P : Point2 K) : Vec3 K := (exists_rep_point P).choose

lemma repVec_ne_zero (P : Point2 K) : repVec P ≠ 0 := (exists_rep_point P).choose_spec.choose

lemma mkPoint_repVec (P : Point2 K) : mkPoint (repVec_ne_zero P) = P :=
  (exists_rep_point P).choose_spec.choose_spec.symm

lemma exists_rep_line (L : Line2 K) : ∃ (b : Vec3 K) (hb : b ≠ 0), L = mkLine hb := by
  let e := Module.finBasisOfFinrankEq K L.1 L.2
  let v0 : Vec3 K := (e 0).1
  let v1 : Vec3 K := (e 1).1
  have hv0 : v0 ≠ 0 := fun h => e.ne_zero 0 (Subtype.ext h)
  have hb : cross3 v0 v1 ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := (cross3_eq_zero_iff hv0).mp h0
    have hdep : e 1 = c • e 0 := Subtype.ext hc
    have hli := e.linearIndependent
    have h01 : (1 : Fin 2) ≠ 0 := by decide
    have := linearIndependent_iff'.mp hli {0, 1} (fun i => if i = 0 then c else -1) (by
      simp [Finset.sum_pair h01.symm, hdep])
    have h1 := this 1 (by simp)
    simp at h1
  refine ⟨cross3 v0 v1, hb, Subtype.ext ?_⟩
  have hle : L.1 ≤ (mkLine hb).1 := by
    intro x hx
    have hx' : (⟨x, hx⟩ : L.1) = e.repr ⟨x, hx⟩ 0 • e 0 + e.repr ⟨x, hx⟩ 1 • e 1 := by
      have hs := (e.sum_repr ⟨x, hx⟩).symm
      rw [Fin.sum_univ_two] at hs
      exact hs
    have hxv : x = e.repr ⟨x, hx⟩ 0 • v0 + e.repr ⟨x, hx⟩ 1 • v1 := congrArg Subtype.val hx'
    rw [mkLine, LinearMap.mem_ker, dot3Lin, LinearMap.coe_mk, AddHom.coe_mk, hxv,
      dot3_add_right, dot3_smul_right, dot3_smul_right, dot3_cross3_left, dot3_cross3_right]
    ring
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [L.2, (mkLine hb).2])

noncomputable def lineNormal (L : Line2 K) : Vec3 K := (exists_rep_line L).choose

lemma lineNormal_ne_zero (L : Line2 K) : lineNormal L ≠ 0 := (exists_rep_line L).choose_spec.choose

lemma mkLine_lineNormal (L : Line2 K) : mkLine (lineNormal_ne_zero L) = L :=
  (exists_rep_line L).choose_spec.choose_spec.symm

lemma point_le_line_iff (P : Point2 K) (L : Line2 K) :
    P.1 ≤ L.1 ↔ dot3 (lineNormal L) (repVec P) = 0 := by
  conv_lhs => rw [← mkPoint_repVec P, ← mkLine_lineNormal L]
  exact mkPoint_le_mkLine_iff (repVec_ne_zero P) (lineNormal_ne_zero L)

/-- Point–line polarity bijection `Point2 K ≃ Line2 K`. -/
noncomputable def dualEquiv : Point2 K ≃ Line2 K where
  toFun P := mkLine (repVec_ne_zero P)
  invFun L := mkPoint (lineNormal_ne_zero L)
  left_inv P := by
    dsimp only
    obtain ⟨c, hc, hce⟩ := (mkLine_eq_iff (lineNormal_ne_zero (mkLine (repVec_ne_zero P)))
      (repVec_ne_zero P)).mp (mkLine_lineNormal _)
    conv_rhs => rw [← mkPoint_repVec P]
    exact (mkPoint_eq_iff (lineNormal_ne_zero _) (repVec_ne_zero P)).mpr ⟨c, hc, hce⟩
  right_inv L := by
    dsimp only
    obtain ⟨c, hc, hce⟩ := (mkPoint_eq_iff (repVec_ne_zero (mkPoint (lineNormal_ne_zero L)))
      (lineNormal_ne_zero L)).mp (mkPoint_repVec _)
    conv_rhs => rw [← mkLine_lineNormal L]
    exact (mkLine_eq_iff (repVec_ne_zero _) (lineNormal_ne_zero L)).mpr ⟨c, hc, hce⟩

lemma point_le_dualEquiv_iff (P Q : Point2 K) :
    P.1 ≤ (dualEquiv Q).1 ↔ Q.1 ≤ (dualEquiv P).1 := by
  conv_lhs => rw [← mkPoint_repVec P]
  conv_rhs => rw [← mkPoint_repVec Q]
  simp only [dualEquiv, Equiv.coe_fn_mk, mkPoint_le_mkLine_iff, dot3_comm]

/-- Unique joining line through two distinct points. -/
lemma existsUnique_line_through {P Q : Point2 K} (hPQ : P ≠ Q) :
    ∃! L : Line2 K, P.1 ≤ L.1 ∧ Q.1 ≤ L.1 := by
  have hcr : cross3 (repVec P) (repVec Q) ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := (cross3_eq_zero_iff (repVec_ne_zero P)).mp h0
    have hc0 : c ≠ 0 := fun h => repVec_ne_zero Q (by simp [hc, h])
    apply hPQ
    rw [← mkPoint_repVec P, ← mkPoint_repVec Q]
    exact (mkPoint_eq_iff (repVec_ne_zero P) (repVec_ne_zero Q)).mpr ⟨c, hc0, hc⟩
  refine ⟨mkLine hcr, ⟨?_, ?_⟩, ?_⟩
  · conv_lhs => rw [← mkPoint_repVec P]
    rw [mkPoint_le_mkLine_iff]; exact dot3_cross3_left _ _
  · conv_lhs => rw [← mkPoint_repVec Q]
    rw [mkPoint_le_mkLine_iff]; exact dot3_cross3_right _ _
  · intro L ⟨hPL, hQL⟩
    rw [point_le_line_iff] at hPL hQL
    -- `lineNormal L` is orthogonal to both `repVec P` and `repVec Q`, hence proportional to `cross3`
    have hle : Submodule.span K {repVec P, repVec Q} ≤ L.1 := by
      rw [Submodule.span_le]
      rintro x (rfl | rfl)
      · exact hPL |> fun h => by rw [← mkLine_lineNormal L]; simpa [mkLine, dot3Lin] using h
      · exact hQL |> fun h => by rw [← mkLine_lineNormal L]; simpa [mkLine, dot3Lin] using h
    have hle' : Submodule.span K {repVec P, repVec Q} ≤ (mkLine hcr).1 := by
      rw [Submodule.span_le]
      rintro x (rfl | rfl)
      · simpa [mkLine, dot3Lin] using dot3_cross3_left (repVec P) (repVec Q)
      · simpa [mkLine, dot3Lin] using dot3_cross3_right (repVec P) (repVec Q)
    have hli : LinearIndependent K ![repVec P, repVec Q] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsum : g 0 • repVec P + g 1 • repVec Q = 0 := by simpa [Fin.sum_univ_two] using hg
      have h1 : g 1 = 0 := by
        by_contra hg1
        have hrel : repVec Q = (-(g 0 / g 1)) • repVec P := by
          ext i
          have hi := congrFun hsum i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
          field_simp [hg1]; linear_combination hi
        exact hcr ((cross3_eq_zero_iff (repVec_ne_zero P)).mpr ⟨-(g 0 / g 1), hrel⟩)
      have h0 : g 0 = 0 := by
        rw [h1, zero_smul, add_zero] at hsum
        exact (smul_eq_zero.mp hsum).resolve_right (repVec_ne_zero P)
      intro i; fin_cases i <;> assumption
    have hspan_eq : Submodule.span K {repVec P, repVec Q} = Submodule.span K (Set.range ![repVec P, repVec Q]) := by
      congr 1; ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor <;> (rintro (rfl | rfl) <;> [exact Or.inl rfl; exact Or.inr rfl])
    have hfr : Module.finrank K (Submodule.span K {repVec P, repVec Q}) = 2 := by
      rw [hspan_eq, finrank_span_eq_card hli, Fintype.card_fin]
    have hEq1 : Submodule.span K {repVec P, repVec Q} = L.1 :=
      Submodule.eq_of_le_of_finrank_eq hle (by rw [hfr, L.2])
    have hEq2 : Submodule.span K {repVec P, repVec Q} = (mkLine hcr).1 :=
      Submodule.eq_of_le_of_finrank_eq hle' (by rw [hfr, (mkLine hcr).2])
    exact Subtype.ext (hEq1.symm.trans hEq2)

lemma card_points_on_line [Fintype K] (L : Line2 K) :
    (Finset.univ.filter (fun P : Point2 K => P.1 ≤ L.1)).card = Fintype.card K + 1 := by
  let q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  -- Map nonzero vectors of `L` to points on `L`; every fiber has size `q - 1`!
  let S : Finset L.1 := Finset.univ.filter (fun v : L.1 => v ≠ 0)
  let T : Finset (Point2 K) := Finset.univ.filter (fun P : Point2 K => P.1 ≤ L.1)
  have hScard : S.card = q * q - 1 := by
    have hLcard : Fintype.card L.1 = q ^ 2 := by
      rw [Module.card_eq_pow_finrank (K := K) (V := L.1), L.2]
    have h0 : (0 : L.1) ∈ (Finset.univ : Finset L.1) := Finset.mem_univ _
    have hS : S = Finset.univ.erase (0 : L.1) := by ext v; simp [S]
    rw [hS, Finset.card_erase_of_mem h0, Finset.card_univ, hLcard, sq]
  let f : L.1 → Point2 K := fun v =>
    if hv : v.1 ≠ 0 then mkPoint hv else mkPoint (lineNormal_ne_zero L)
  have hmaps : ∀ v ∈ S, f v ∈ T := by
    intro v hv
    have hv0 : v.1 ≠ 0 := fun h => (Finset.mem_filter.mp hv).2 (Subtype.ext h)
    dsimp only [T, f]
    rw [Finset.mem_filter, dif_pos hv0]
    exact ⟨Finset.mem_univ _, by simp [mkPoint, Submodule.span_singleton_le_iff_mem, v.2]⟩
  have hfiber : ∀ P ∈ T, (S.filter (fun v => f v = P)).card = q - 1 := by
    intro P hP
    have hPL : P.1 ≤ L.1 := (Finset.mem_filter.mp hP).2
    have hvP : repVec P ∈ P.1 := by
      have h1 : repVec P ∈ (mkPoint (repVec_ne_zero P)).1 :=
        Submodule.subset_span (Set.mem_singleton (repVec P))
      rwa [mkPoint_repVec P] at h1
    have hvL : repVec P ∈ L.1 := hPL hvP
    let g : K → L.1 := fun c => ⟨c • repVec P, L.1.smul_mem c hvL⟩
    have himg : S.filter (fun v => f v = P) = (Finset.univ.erase (0 : K)).image g := by
      ext v
      simp only [Finset.mem_filter, S, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_erase, ne_eq, and_true]
      constructor
      · rintro ⟨hvne, hfv⟩
        have hv0 : v.1 ≠ 0 := fun h => hvne (Subtype.ext h)
        simp only [f, dif_pos hv0] at hfv
        conv_rhs at hfv => rw [← mkPoint_repVec P]
        obtain ⟨c, hc, hce⟩ := (mkPoint_eq_iff (repVec_ne_zero P) hv0).mp hfv.symm
        exact ⟨c, hc, Subtype.ext hce.symm⟩
      · rintro ⟨c, hc, rfl⟩
        have hv0 : c • repVec P ≠ 0 := smul_ne_zero hc (repVec_ne_zero P)
        refine ⟨fun h => hv0 (congrArg Subtype.val h), ?_⟩
        simp only [f, g, dif_pos hv0]
        conv_rhs => rw [← mkPoint_repVec P]
        exact ((mkPoint_eq_iff (repVec_ne_zero P) hv0).mpr ⟨c, hc, rfl⟩).symm
    rw [himg, Finset.card_image_of_injective]
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    · intro c₁ c₂ h
      have hv : c₁ • repVec P = c₂ • repVec P := congrArg Subtype.val h
      have hsub : (c₁ - c₂) • repVec P = 0 := by rw [sub_smul, hv, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (repVec_ne_zero P))
  have hcount : S.card = T.card * (q - 1) := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ P ∈ T, (S.filter (fun v => f v = P)).card
        = ∑ _P ∈ T, (q - 1) := Finset.sum_congr rfl hfiber
      _ = T.card * (q - 1) := by simp
  have hmul : (q + 1) * (q - 1) = q * q - 1 := by
    zify [show 1 ≤ q by omega, show 1 ≤ q * q by nlinarith]; ring
  rw [hScard, ← hmul] at hcount
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q - 1) hcount.symm

lemma card_lines_through_point [Fintype K] (P : Point2 K) :
    (Finset.univ.filter (fun L : Line2 K => P.1 ≤ L.1)).card = Fintype.card K + 1 := by
  have h := card_points_on_line (dualEquiv P)
  rw [← h]
  apply Finset.card_bij (fun L _ => dualEquiv.symm L)
  · intro L hL
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL ⊢
    have h1 := (point_le_dualEquiv_iff P (dualEquiv.symm L)).mp
    rw [Equiv.apply_symm_apply] at h1
    exact h1 hL
  · intro L₁ _ L₂ _ heq; exact dualEquiv.symm.injective heq
  · intro Q hQ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ
    refine ⟨dualEquiv Q, ?_, dualEquiv.symm_apply_apply Q⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (point_le_dualEquiv_iff P Q).mpr hQ

end PG2Basic

/-! ## Dual Codewords, Weighted Excess, and Prime-Field Lower Bound -/

section Codeword

variable {K : Type*} [Field K] [Fintype K] {p : ℕ}

/-- A `p`-ary dual codeword of `PG(2, K)`: sums to `0` on every projective line. -/
def IsDualCodeword (w : Point2 K → ZMod p) : Prop :=
  ∀ L : Line2 K, ∑ P : Point2 K, (if P.1 ≤ L.1 then w P else 0) = 0

/-- Support of a codeword. -/
noncomputable def wordSupp (w : Point2 K → ZMod p) : Finset (Point2 K) :=
  Finset.univ.filter (fun P => w P ≠ 0)

/-- Nonzero symbol set of a codeword. -/
noncomputable def symbolSet (w : Point2 K → ZMod p) : Finset (ZMod p) :=
  (wordSupp w).image w

lemma isDualCodeword_smul {w : Point2 K → ZMod p} (hw : IsDualCodeword w) (c : ZMod p) :
    IsDualCodeword (fun P => c * w P) := by
  intro L
  have h1 : (∑ P : Point2 K, if P.1 ≤ L.1 then c * w P else 0) =
      c * ∑ P : Point2 K, if P.1 ≤ L.1 then w P else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro P _; split_ifs <;> ring
  rw [h1, hw L, mul_zero]

lemma total_word_sum_zero [Fact p.Prime] [CharP K p]
    {w : Point2 K → ZMod p} (hw : IsDualCodeword w) :
    ∑ P : Point2 K, w P = 0 := by
  let q := Fintype.card K
  obtain ⟨e, _, hcard⟩ := FiniteField.card K p
  have hpq : p ∣ q := by
    rw [show q = Fintype.card K from rfl, hcard]
    exact dvd_pow_self p (PNat.ne_zero e)
  let P₀ : Point2 K := mkPoint (v := ![1, 0, 0]) (by
    intro h; have := congrFun h 0; simp at this)
  let linesP0 := Finset.univ.filter (fun L : Line2 K => P₀.1 ≤ L.1)
  have hsumL : ∑ L ∈ linesP0, ∑ P : Point2 K, (if P.1 ≤ L.1 then w P else 0) = 0 :=
    Finset.sum_eq_zero (fun L _ => hw L)
  rw [Finset.sum_comm] at hsumL
  have hterm : ∀ P : Point2 K,
      (∑ L ∈ linesP0, if P.1 ≤ L.1 then w P else 0) = w P := by
    intro P
    by_cases hP : P = P₀
    · rw [hP]
      have h1 : ∀ L ∈ linesP0, (if P₀.1 ≤ L.1 then w P₀ else 0) = w P₀ := by
        intro L hL; rw [if_pos (Finset.mem_filter.mp hL).2]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, card_lines_through_point P₀]
      have hq0 : (Fintype.card K : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpq
      simp [hq0]
    · obtain ⟨L₀, ⟨hP0L, hPL⟩, huniq⟩ := existsUnique_line_through (Ne.symm hP)
      have hL0mem : L₀ ∈ linesP0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP0L⟩
      rw [Finset.sum_eq_single L₀]
      · rw [if_pos hPL]
      · intro L hL hne
        rw [if_neg]
        intro hPL'
        exact hne (huniq L ⟨(Finset.mem_filter.mp hL).2, hPL'⟩)
      · intro hnot; exact absurd hL0mem hnot
  simpa [hterm] using hsumL

lemma exists_bisecant_through [Fact p.Prime]
    {w : Point2 K → ZMod p} (hw : IsDualCodeword w)
    (hd : (wordSupp w).card < 2 * Fintype.card K + 3)
    {P₀ : Point2 K} (hP₀ : P₀ ∈ wordSupp w) :
    ∃ Q ∈ wordSupp w, Q ≠ P₀ ∧ w Q = -w P₀ := by
  let linesP0 := Finset.univ.filter (fun L : Line2 K => P₀.1 ≤ L.1)
  have hlines_card : linesP0.card = Fintype.card K + 1 := card_lines_through_point P₀
  -- Partition `wordSupp w \ {P₀}` by the unique line through `P₀` and `Q`
  let other := (wordSupp w).erase P₀
  have hcard_other : other.card = (wordSupp w).card - 1 := Finset.card_erase_of_mem hP₀
  have hsum_lines : ∑ L ∈ linesP0, (other.filter (fun Q => Q.1 ≤ L.1)).card = other.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext Q
      simp only [Finset.mem_biUnion, Finset.mem_filter, other, Finset.mem_erase, wordSupp,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, _, ⟨hQne, hQw⟩, _⟩; exact ⟨hQne, hQw⟩
      · rintro ⟨hQne, hQw⟩
        obtain ⟨L, ⟨hP0L, hQL⟩, _⟩ := existsUnique_line_through (Ne.symm hQne)
        exact ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP0L⟩, ⟨hQne, hQw⟩, hQL⟩
    · intro L₁ hL₁ L₂ hL₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro Q hQ₁ hQ₂
      have hQne : Q ≠ P₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hQ₁).1).1
      obtain ⟨L, _, huniq⟩ := existsUnique_line_through (Ne.symm hQne)
      have h1 := huniq L₁ ⟨(Finset.mem_filter.mp hL₁).2, (Finset.mem_filter.mp hQ₁).2⟩
      have h2 := huniq L₂ ⟨(Finset.mem_filter.mp hL₂).2, (Finset.mem_filter.mp hQ₂).2⟩
      exact hne (h1.trans h2.symm)
  -- Every line through `P₀` has at least 1 other point of `wordSupp w`
  have hge1 : ∀ L ∈ linesP0, 1 ≤ (other.filter (fun Q => Q.1 ≤ L.1)).card := by
    intro L hL
    by_contra h0
    have hemp : other.filter (fun Q => Q.1 ≤ L.1) = ∅ := Finset.card_eq_zero.mp (by omega)
    have hLsum := hw L
    rw [Finset.sum_eq_single P₀] at hLsum
    · rw [if_pos (Finset.mem_filter.mp hL).2] at hLsum
      exact (Finset.mem_filter.mp hP₀).2 hLsum
    · intro Q _ hQne
      by_cases hQL : Q.1 ≤ L.1
      · by_cases hQw : w Q = 0
        · simp [hQL, hQw]
        · exfalso
          have hmem : Q ∈ other.filter (fun Q => Q.1 ≤ L.1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hQne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQw⟩⟩, hQL⟩
          rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
      · simp [hQL]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  -- Not every line can have ≥ 2 other points (otherwise `other.card ≥ 2(q+1)`)
  have hex1 : ∃ L ∈ linesP0, (other.filter (fun Q => Q.1 ≤ L.1)).card = 1 := by
    by_contra hall
    push Not at hall
    have hge2 : ∀ L ∈ linesP0, 2 ≤ (other.filter (fun Q => Q.1 ≤ L.1)).card := fun L hL => by
      have := hge1 L hL; have := hall L hL; omega
    have hle : 2 * linesP0.card ≤ other.card := by
      rw [← hsum_lines, mul_comm]
      calc linesP0.card * 2 = ∑ _L ∈ linesP0, 2 := by simp
        _ ≤ ∑ L ∈ linesP0, (other.filter (fun Q => Q.1 ≤ L.1)).card := Finset.sum_le_sum hge2
    omega
  obtain ⟨L, hL, hcard1⟩ := hex1
  obtain ⟨Q, hQset⟩ := Finset.card_eq_one.mp hcard1
  have hQmem : Q ∈ other.filter (fun Q => Q.1 ≤ L.1) := by rw [hQset]; simp
  have hQother := (Finset.mem_filter.mp hQmem).1
  have hQne : Q ≠ P₀ := (Finset.mem_erase.mp hQother).1
  have hQsupp : Q ∈ wordSupp w := (Finset.mem_erase.mp hQother).2
  have hQL : Q.1 ≤ L.1 := (Finset.mem_filter.mp hQmem).2
  have hLsum := hw L
  have hpair : ∑ P : Point2 K, (if P.1 ≤ L.1 then w P else 0) = w P₀ + w Q := by
    rw [← Finset.sum_subset (Finset.subset_univ ({P₀, Q} : Finset (Point2 K)))]
    · rw [Finset.sum_pair hQne.symm, if_pos (Finset.mem_filter.mp hL).2, if_pos hQL]
    · intro P _ hPnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hPnot
      by_cases hPL : P.1 ≤ L.1
      · by_cases hPw : w P = 0
        · simp [hPL, hPw]
        · exfalso
          have hmem : P ∈ other.filter (fun R => R.1 ≤ L.1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hPnot.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPw⟩⟩, hPL⟩
          rw [hQset, Finset.mem_singleton] at hmem
          exact hPnot.2 hmem
      · simp [hPL]
  rw [hpair] at hLsum
  exact ⟨Q, hQsupp, hQne, eq_neg_of_add_eq_zero_right hLsum⟩

/-- Rescaled codeword `P ↦ lam⁻¹ * w P` and integer weights in `[1, p - 1]` on `wordSupp w`. -/
noncomputable def intWeight [NeZero p] (w : Point2 K → ZMod p) (P : Point2 K) : ℕ :=
  (w P).val

lemma intWeight_pos_of_mem_supp [NeZero p] {w : Point2 K → ZMod p} {P : Point2 K}
    (hP : P ∈ wordSupp w) : 1 ≤ intWeight w P := by
  have hne : w P ≠ 0 := (Finset.mem_filter.mp hP).2
  have hval : (w P).val ≠ 0 := fun h => hne ((ZMod.val_eq_zero _).mp h)
  unfold intWeight
  omega

lemma intWeight_add_neg [Fact p.Prime] {w : Point2 K → ZMod p} {P : Point2 K}
    (hP : P ∈ wordSupp w) :
    intWeight w P + intWeight (fun Q => -w Q) P = p := by
  have hvpos : 0 < (w P).val := intWeight_pos_of_mem_supp hP
  have hvlt : (w P).val < p := ZMod.val_lt (w P)
  have hneg : (-w P).val = p - (w P).val := by
    rw [ZMod.neg_val', Nat.mod_eq_of_lt (by omega)]
  change (w P).val + (-w P).val = p
  omega

/-- Weighted excess `D = ∑ wt - (p - 1)q - p` when some marked point has weight `1`. -/
noncomputable def weightedExcess [NeZero p] (w : Point2 K → ZMod p) : ℤ :=
  (∑ P ∈ wordSupp w, (intWeight w P : ℤ)) - ((p : ℤ) - 1) * (Fintype.card K : ℤ) - (p : ℤ)

lemma weightedExcess_nonneg_and_dvd [Fact p.Prime] [CharP K p]
    {w : Point2 K → ZMod p} (hw : IsDualCodeword w)
    {P₀ : Point2 K} (hP₀ : w P₀ = 1) :
    0 ≤ weightedExcess w ∧ (p : ℤ) ∣ weightedExcess w := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h1val : intWeight w P₀ = 1 := by
    unfold intWeight; rw [hP₀]; exact ZMod.val_one p
  have hP0supp : P₀ ∈ wordSupp w := by
    simp only [wordSupp, Finset.mem_filter, Finset.mem_univ, true_and, hP₀]
    exact one_ne_zero
  -- On every line through `P₀`, integer sum of weights is a positive multiple of `p`, hence `≥ p`
  let linesP0 := Finset.univ.filter (fun L : Line2 K => P₀.1 ≤ L.1)
  have hline_ge : ∀ L ∈ linesP0, (p : ℤ) ≤ ∑ P ∈ wordSupp w, (if P.1 ≤ L.1 then (intWeight w P : ℤ) else 0) := by
    intro L hL
    have hLsum := hw L
    have hmod : ((∑ P ∈ wordSupp w, if P.1 ≤ L.1 then intWeight w P else 0 : ℕ) : ZMod p) = 0 := by
      push_cast
      have heq : (∑ P ∈ wordSupp w, if P.1 ≤ L.1 then ((intWeight w P : ℕ) : ZMod p) else 0) =
          ∑ P : Point2 K, if P.1 ≤ L.1 then w P else 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ (wordSupp w))]
        · apply Finset.sum_congr rfl
          intro P _; split_ifs
          · exact ZMod.natCast_zmod_val (w P)
          · rfl
        · intro P _ hnot
          have h0 : w P = 0 := by
            by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          simp [h0]
      rw [heq, hLsum]
    have hdvd : p ∣ ∑ P ∈ wordSupp w, if P.1 ≤ L.1 then intWeight w P else 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mp hmod
    have hpos : 0 < ∑ P ∈ wordSupp w, if P.1 ≤ L.1 then intWeight w P else 0 := by
      have hterm : 1 ≤ (if P₀.1 ≤ L.1 then intWeight w P₀ else 0) := by
        rw [if_pos (Finset.mem_filter.mp hL).2, h1val]
      have hle := Finset.single_le_sum (f := fun P => if P.1 ≤ L.1 then intWeight w P else 0)
        (fun _ _ => Nat.zero_le _) hP0supp
      omega
    have hge_nat : p ≤ ∑ P ∈ wordSupp w, if P.1 ≤ L.1 then intWeight w P else 0 :=
      Nat.le_of_dvd hpos hdvd
    have hcast : ((∑ P ∈ wordSupp w, if P.1 ≤ L.1 then intWeight w P else 0 : ℕ) : ℤ) =
        ∑ P ∈ wordSupp w, if P.1 ≤ L.1 then (intWeight w P : ℤ) else 0 := by
      push_cast; apply Finset.sum_congr rfl; intro P _; split_ifs <;> simp
    omega
  -- Sum over all `q + 1` lines through `P₀`
  have hsum_ge : ((Fintype.card K : ℤ) + 1) * (p : ℤ) ≤
      ∑ L ∈ linesP0, ∑ P ∈ wordSupp w, (if P.1 ≤ L.1 then (intWeight w P : ℤ) else 0) := by
    calc ((Fintype.card K : ℤ) + 1) * (p : ℤ)
        = ∑ _L ∈ linesP0, (p : ℤ) := by
          rw [Finset.sum_const, nsmul_eq_mul, card_lines_through_point P₀]; push_cast; ring
      _ ≤ ∑ L ∈ linesP0, ∑ P ∈ wordSupp w, (if P.1 ≤ L.1 then (intWeight w P : ℤ) else 0) :=
          Finset.sum_le_sum hline_ge
  rw [Finset.sum_comm] at hsum_ge
  have hswap : (∑ P ∈ wordSupp w, ∑ L ∈ linesP0, if P.1 ≤ L.1 then (intWeight w P : ℤ) else 0) =
      (Fintype.card K : ℤ) + ∑ P ∈ wordSupp w, (intWeight w P : ℤ) := by
    have hterm : ∀ P ∈ wordSupp w,
        (∑ L ∈ linesP0, if P.1 ≤ L.1 then (intWeight w P : ℤ) else 0) =
          (intWeight w P : ℤ) + if P = P₀ then (Fintype.card K : ℤ) else 0 := by
      intro P _
      by_cases hP : P = P₀
      · rw [hP]
        have h1 : ∀ L ∈ linesP0, (if P₀.1 ≤ L.1 then (intWeight w P₀ : ℤ) else 0) = 1 := by
          intro L hL; rw [if_pos (Finset.mem_filter.mp hL).2, h1val]; norm_num
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, card_lines_through_point P₀,
          if_pos rfl, h1val]
        push_cast; ring
      · obtain ⟨L₀, ⟨hP0L, hPL⟩, huniq⟩ := existsUnique_line_through (Ne.symm hP)
        have hL0mem : L₀ ∈ linesP0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP0L⟩
        rw [Finset.sum_eq_single L₀, if_pos hPL, if_neg hP, add_zero]
        · intro L hL hne; rw [if_neg]; intro hPL'
          exact hne (huniq L ⟨(Finset.mem_filter.mp hL).2, hPL'⟩)
        · intro hnot; exact absurd hL0mem hnot
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hP0supp, add_comm]
  rw [hswap] at hsum_ge
  refine ⟨by unfold weightedExcess; linarith, ?_⟩
  -- Divisibility by `p`: `∑ intWeight ≡ 0 (mod p)` and `p ∣ q`
  obtain ⟨e, _, hcard⟩ := FiniteField.card K p
  have hpq : (p : ℤ) ∣ (Fintype.card K : ℤ) := by
    have : p ∣ Fintype.card K := by rw [hcard]; exact dvd_pow_self p (PNat.ne_zero e)
    exact_mod_cast this
  have hsum_mod : ((∑ P ∈ wordSupp w, intWeight w P : ℕ) : ZMod p) = 0 := by
    push_cast
    have heq : (∑ P ∈ wordSupp w, ((intWeight w P : ℕ) : ZMod p)) = ∑ P : Point2 K, w P := by
      rw [← Finset.sum_subset (Finset.subset_univ (wordSupp w))]
      · apply Finset.sum_congr rfl; intro P _; exact ZMod.natCast_zmod_val (w P)
      · intro P _ hnot; by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    rw [heq]; exact total_word_sum_zero hw
  have hsum_dvd : (p : ℤ) ∣ ∑ P ∈ wordSupp w, (intWeight w P : ℤ) := by
    have hnat : p ∣ ∑ P ∈ wordSupp w, intWeight w P := (ZMod.natCast_eq_zero_iff _ _).mp hsum_mod
    have hcast : ((∑ P ∈ wordSupp w, intWeight w P : ℕ) : ℤ) = ∑ P ∈ wordSupp w, (intWeight w P : ℤ) := by
      push_cast; rfl
    rw [← hcast]; exact_mod_cast hnat
  unfold weightedExcess
  exact dvd_sub (dvd_sub hsum_dvd (dvd_mul_of_dvd_right hpq _)) (dvd_refl _)

lemma weightedExcess_add_neg [Fact p.Prime] (w : Point2 K → ZMod p) :
    weightedExcess w + weightedExcess (fun P => -w P) =
      (p : ℤ) * ((wordSupp w).card : ℤ) - 2 * ((p : ℤ) - 1) * (Fintype.card K : ℤ) - 2 * (p : ℤ) := by
  have hsupp_eq : wordSupp (fun P => -w P) = wordSupp w := by
    ext P; simp [wordSupp]
  unfold weightedExcess
  rw [hsupp_eq]
  have hsum : (∑ P ∈ wordSupp w, (intWeight w P : ℤ)) +
      (∑ P ∈ wordSupp w, (intWeight (fun Q => -w Q) P : ℤ)) =
      (p : ℤ) * ((wordSupp w).card : ℤ) := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ P ∈ wordSupp w,
        (intWeight w P : ℤ) + (intWeight (fun Q => -w Q) P : ℤ) = (p : ℤ) := by
      intro P hP; exact_mod_cast intWeight_add_neg hP
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, mul_comm]
  linarith

/-- Immediate prime-field lower bound (`q = p`): every nonzero dual codeword has weight `≥ 2p`. -/
theorem prime_field_plane_lower_bound [Fact p.Prime] [CharP K p]
    (hp3 : 3 ≤ p) (hq : Fintype.card K = p)
    {w : Point2 K → ZMod p} (hw : IsDualCodeword w) (hne : (wordSupp w).Nonempty) :
    2 * p ≤ (wordSupp w).card := by
  by_contra hlt
  push Not at hlt
  obtain ⟨P₀, hP₀⟩ := hne
  have hlt2 : (wordSupp w).card < 2 * Fintype.card K + 3 := by omega
  obtain ⟨Q₀, hQ₀, _, hQneg⟩ := exists_bisecant_through hw hlt2 hP₀
  have hlam : w P₀ ≠ 0 := (Finset.mem_filter.mp hP₀).2
  let w₁ : Point2 K → ZMod p := fun P => (w P₀)⁻¹ * w P
  have hw₁ : IsDualCodeword w₁ := isDualCodeword_smul hw _
  have hw₁_P0 : w₁ P₀ = 1 := inv_mul_cancel₀ hlam
  have hw₁_neg_Q0 : -w₁ Q₀ = 1 := by
    simp only [w₁, hQneg, mul_neg, neg_neg]; exact inv_mul_cancel₀ hlam
  have hw₁_neg : IsDualCodeword (fun P => -w₁ P) := by
    convert isDualCodeword_smul hw₁ (-1) using 1
    ext P; simp
  have hD1 := (weightedExcess_nonneg_and_dvd hw₁ hw₁_P0).1
  have hD2 := (weightedExcess_nonneg_and_dvd hw₁_neg hw₁_neg_Q0).1
  have hsupp1 : wordSupp w₁ = wordSupp w := by
    ext P
    simp only [wordSupp, Finset.mem_filter, Finset.mem_univ, true_and, w₁, mul_ne_zero_iff]
    exact and_iff_right (inv_ne_zero hlam)
  have hsum := weightedExcess_add_neg w₁
  rw [hsupp1, hq] at hsum
  have h2p := prime_field_lower_bound (p := (p : ℤ)) (d := ((wordSupp w).card : ℤ))
    (D1 := weightedExcess w₁) (D2 := weightedExcess (fun P => -w₁ P))
    (by omega) hD1 hD2 hsum
  omega

end Codeword

/-! ## Classical `(x, x^p)` Graph Construction: Matching Upper Bound `2q - (q - p) / (p - 1)` -/

section GraphUpper

variable {K : Type*} [Field K] [Fintype K] {p : ℕ}

omit [Fintype K] in
lemma zmod_val_cast_injective [Fact p.Prime] [CharP K p] :
    Function.Injective (fun c : ZMod p => (c.val : K)) := by
  intro c₁ c₂ heq
  have hle_case : ∀ a b : ZMod p, a.val ≤ b.val → (a.val : K) = (b.val : K) → a = b := by
    intro a b hle h
    have hsub : ((b.val - a.val : ℕ) : K) = 0 := by
      rw [Nat.cast_sub hle, h, sub_self]
    have hdvd : p ∣ b.val - a.val := (CharP.cast_eq_zero_iff K p (b.val - a.val)).mp hsub
    have hlt : b.val - a.val < p := lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt b)
    have hz : b.val - a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    exact ZMod.val_injective p (by omega)
  rcases le_total c₁.val c₂.val with h | h
  · exact hle_case c₁ c₂ h heq
  · exact (hle_case c₂ c₁ h heq.symm).symm

omit [Fintype K] in
lemma zmod_val_cast_pow_prime [Fact p.Prime] [CharP K p] (c : ZMod p) :
    ((c.val : K)) ^ p = (c.val : K) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  induction c.val with
  | zero => simp [zero_pow hp0]
  | succ k ih =>
    push_cast
    rw [add_pow_char, ih, one_pow]

omit [Fintype K] in
lemma exists_zmod_of_pow_prime_eq [Fact p.Prime] [CharP K p] (a : K) (ha : a ^ p = a) :
    ∃ c : ZMod p, (c.val : K) = a := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let P : Polynomial K := Polynomial.X ^ p - Polynomial.X
  have hPne : P ≠ 0 := by
    intro h0
    have hc := congrArg (fun r : Polynomial K => r.coeff p) h0
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, if_neg (show (1 : ℕ) ≠ p by omega), sub_zero, Polynomial.coeff_zero] at hc
    exact one_ne_zero hc
  have hPdeg : P.natDegree ≤ p := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · simp
    · exact (Polynomial.natDegree_X_le).trans (by omega)
  let fpSet : Finset K := (Finset.univ : Finset (ZMod p)).image (fun c : ZMod p => (c.val : K))
  have hfp_card : fpSet.card = p := by
    rw [Finset.card_image_of_injective _ (zmod_val_cast_injective (K := K) (p := p)),
      Finset.card_univ, ZMod.card]
  have hfp_roots : ∀ x ∈ fpSet, x ∈ P.roots := by
    intro x hx
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
    exact zmod_val_cast_pow_prime c
  by_contra hnot
  have ha_not : a ∉ fpSet := by
    intro hmem; obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hmem; exact hnot ⟨c, hc⟩
  have ha_root : a ∈ P.roots := by
    rw [Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
    simp [P, ha]
  have hsub : (insert a fpSet).val ≤ P.roots := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x ∈ insert a fpSet
    · rw [Multiset.count_eq_one_of_mem (insert a fpSet).nodup hx]
      have hxr : x ∈ P.roots := by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact ha_root
        · exact hfp_roots x hx'
      exact Nat.succ_le_of_lt (Multiset.count_pos.mpr hxr)
    · rw [Multiset.count_eq_zero.mpr hx]; exact Nat.zero_le _
  have hcard_le := Multiset.card_le_card hsub
  have hcard_ins : (insert a fpSet).card = p + 1 := by
    rw [Finset.card_insert_of_notMem ha_not, hfp_card]
  have hcr := Polynomial.card_roots' P
  simp only [Finset.card_val] at hcard_le
  omega

lemma card_sub_dvd_and_h [Fact p.Prime] [CharP K p] :
    (p - 1) ∣ (Fintype.card K - p) ∧ (p - 1) ∣ (Fintype.card K - 1) := by
  obtain ⟨e, _, hcard⟩ := FiniteField.card K p
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have h1 : (p - 1) ∣ (Fintype.card K - 1) := by
    rw [hcard]
    have := Nat.sub_dvd_pow_sub_pow p 1 (e : ℕ)
    simpa using this
  have h2 : (p - 1) ∣ (Fintype.card K - p) := by
    have hq_ge_p : p ≤ Fintype.card K := by
      rw [hcard]; exact Nat.le_self_pow (PNat.ne_zero e) p
    have hsplit : Fintype.card K - 1 = (Fintype.card K - p) + (p - 1) := by omega
    rw [hsplit] at h1
    exact (Nat.dvd_add_left (dvd_refl (p - 1))).mp h1
  exact ⟨h2, h1⟩

/-- Exact cardinality of the image of `u ↦ u^(p - 1)` on `Kˣ`: `(q - 1) / (p - 1)`. -/
lemma card_p_sub_one_powers [Fact p.Prime] [CharP K p] :
    ((Finset.univ.erase (0 : K)).image (fun u : K => u ^ (p - 1))).card * (p - 1) =
      Fintype.card K - 1 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let S : Finset K := Finset.univ.erase 0
  let f : K → K := fun u => u ^ (p - 1)
  have hmaps : ∀ u ∈ S, f u ∈ S.image f := fun u hu => Finset.mem_image_of_mem f hu
  -- Every fiber `{u ∈ S | u^(p-1) = m}` has size `p - 1` because `u^(p-1) = u₀^(p-1) ↔ (u/u₀) ∈ F_pˣ`!
  have hfiber : ∀ m ∈ S.image f, (S.filter (fun u => f u = m)).card = p - 1 := by
    intro m hm
    obtain ⟨u₀, hu₀S, rfl⟩ := Finset.mem_image.mp hm
    have hu₀ : u₀ ≠ 0 := (Finset.mem_erase.mp hu₀S).1
    let g : ZMod p → K := fun c => (c.val : K) * u₀
    have himg : S.filter (fun u => f u = f u₀) = (Finset.univ.erase (0 : ZMod p)).image g := by
      ext u
      simp only [Finset.mem_filter, S, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image]
      constructor
      · rintro ⟨hu, hpow⟩
        dsimp only [f] at hpow
        have hrat : (u / u₀) ^ (p - 1) = 1 := by
          rw [div_pow, hpow, div_self (pow_ne_zero _ hu₀)]
        have hfp : (u / u₀) ^ p = u / u₀ := by
          have : p = (p - 1) + 1 := by omega
          rw [this, pow_succ, hrat, one_mul]
        obtain ⟨c, hc⟩ := exists_zmod_of_pow_prime_eq (K := K) (p := p) (u / u₀) hfp
        have hcne : c ≠ 0 := by
          intro h0; subst h0; simp at hc
          exact hu (div_eq_zero_iff.mp hc.symm |>.resolve_right hu₀)
        exact ⟨c, hcne, by dsimp only [g]; rw [hc, div_mul_cancel₀ _ hu₀]⟩
      · rintro ⟨c, hcne, rfl⟩
        have hcK : (c.val : K) ≠ 0 := by
          intro h0
          have hdvd := (CharP.cast_eq_zero_iff K p c.val).mp h0
          have hlt := ZMod.val_lt c
          have hv0 : c.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
          exact hcne ((ZMod.val_eq_zero c).mp hv0)
        refine ⟨mul_ne_zero hcK hu₀, ?_⟩
        dsimp only [f, g]
        rw [mul_pow]
        have hcp : ((c.val : K)) ^ p = (c.val : K) := zmod_val_cast_pow_prime c
        have hcp1 : ((c.val : K)) ^ (p - 1) = 1 := by
          apply mul_right_cancel₀ hcK
          have : p = (p - 1) + 1 := by omega
          rw [one_mul, ← pow_succ, ← this, hcp]
        rw [hcp1, one_mul]
    rw [himg, Finset.card_image_of_injective]
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    · intro c₁ c₂ heq
      exact zmod_val_cast_injective (K := K) (p := p) (mul_right_cancel₀ hu₀ heq)
  have hcount : S.card = (S.image f).card * (p - 1) := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ m ∈ S.image f, (S.filter (fun u => f u = m)).card
        = ∑ _m ∈ S.image f, (p - 1) := Finset.sum_congr rfl hfiber
      _ = (S.image f).card * (p - 1) := by simp
  have hScard : S.card = Fintype.card K - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  rw [← hcount, hScard]

/-- **Matching Classical Upper Bound:** There exists a dual codeword of `PG(2, K)` of exact weight
`2q - (q - p) / (p - 1)` (the `(x, x^p)` graph plus undetermined directions at infinity). -/
theorem exists_dual_codeword_of_weight_d0 [Fact p.Prime] [CharP K p] :
    ∃ w : Point2 K → ZMod p,
      IsDualCodeword w ∧
      (wordSupp w).card = 2 * Fintype.card K - (Fintype.card K - p) / (p - 1) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let q := Fintype.card K
  let Dset : Finset K := (Finset.univ.erase (0 : K)).image (fun u : K => u ^ (p - 1))
  -- Affine graph points `A = { [x : x^p : 1] | x ∈ K }`
  let ptA : K → Point2 K := fun x =>
    mkPoint (v := ![x, x ^ p, 1]) (by intro h; have := congrFun h 2; simp at this)
  -- Undetermined points at infinity: `[0 : 1 : 0]` plus `[1 : m : 0]` for `m ∉ Dset`
  let ptVert : Point2 K :=
    mkPoint (v := ![0, 1, 0]) (by intro h; have := congrFun h 1; simp at this)
  let ptInf : K → Point2 K := fun m =>
    mkPoint (v := ![1, m, 0]) (by intro h; have := congrFun h 0; simp at this)
  let Aset : Finset (Point2 K) := Finset.univ.image ptA
  let Bset : Finset (Point2 K) := insert ptVert ((Finset.univ \ Dset).image ptInf)
  have hAinj : Function.Injective ptA := by
    intro x₁ x₂ h
    obtain ⟨c, _, hc⟩ := (mkPoint_eq_iff _ _).mp h
    have h2 : (1 : K) = c * 1 := by simpa [Pi.smul_apply, smul_eq_mul] using congrFun hc 2
    have h0 : x₂ = c * x₁ := by simpa [Pi.smul_apply, smul_eq_mul] using congrFun hc 0
    have hc1 : c = 1 := by linear_combination -h2
    rw [hc1, one_mul] at h0; exact h0.symm
  have hIinj : Function.Injective ptInf := by
    intro m₁ m₂ h
    obtain ⟨c, _, hc⟩ := (mkPoint_eq_iff _ _).mp h
    have h0 : (1 : K) = c * 1 := by simpa [Pi.smul_apply, smul_eq_mul] using congrFun hc 0
    have h1 : m₂ = c * m₁ := by simpa [Pi.smul_apply, smul_eq_mul] using congrFun hc 1
    have hc1 : c = 1 := by linear_combination -h0
    rw [hc1, one_mul] at h1; exact h1.symm
  have hVert_not_inf : ptVert ∉ (Finset.univ \ Dset).image ptInf := by
    intro hmem
    obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hmem
    obtain ⟨c, _, hc⟩ := (mkPoint_eq_iff _ _).mp hm
    have h0 : (0 : K) = c * 1 := by simpa [Pi.smul_apply, smul_eq_mul] using congrFun hc 0
    have h1 : (1 : K) = c * m := by simpa [Pi.smul_apply, smul_eq_mul] using congrFun hc 1
    have hc0 : c = 0 := by linear_combination -h0
    rw [hc0, zero_mul] at h1; exact one_ne_zero h1
  have hdisj : Disjoint Aset Bset := by
    rw [Finset.disjoint_left]
    intro P hPA hPB
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hPA
    rcases Finset.mem_insert.mp hPB with hV | hI
    · obtain ⟨c, _, hc⟩ := (mkPoint_eq_iff _ _).mp hV
      have h2 : (0 : K) = c * 1 := by simpa [Pi.smul_apply, smul_eq_mul] using congrFun hc 2
      have h1 : (1 : K) = c * x ^ p := by simpa [Pi.smul_apply, smul_eq_mul] using congrFun hc 1
      have hc0 : c = 0 := by linear_combination -h2
      rw [hc0, zero_mul] at h1; exact one_ne_zero h1
    · obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hI
      obtain ⟨c, _, hc⟩ := (mkPoint_eq_iff _ _).mp hm
      have h2 : (1 : K) = c * 0 := by simpa [Pi.smul_apply, smul_eq_mul] using congrFun hc 2
      simp at h2
  let w : Point2 K → ZMod p := fun P =>
    if P ∈ Aset then 1 else if P ∈ Bset then -1 else 0
  have hAcard : Aset.card = q := by
    rw [Finset.card_image_of_injective _ hAinj, Finset.card_univ]
  have hDcard : Dset.card = (q - 1) / (p - 1) := by
    have h1 := card_p_sub_one_powers (K := K) (p := p)
    rw [← h1, Nat.mul_div_cancel _ (by omega : 0 < p - 1)]
  have hBcard : Bset.card = q - (q - p) / (p - 1) := by
    have ⟨hdvd_qp, hdvd_q1⟩ := card_sub_dvd_and_h (K := K) (p := p)
    obtain ⟨e, _, he⟩ := FiniteField.card K p
    have hqp : p ≤ q := by dsimp only [q]; rw [he]; exact Nat.le_self_pow (PNat.ne_zero e) p
    rw [Finset.card_insert_of_notMem hVert_not_inf, Finset.card_image_of_injective _ hIinj,
      Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hDcard]
    have hrel : (q - 1) / (p - 1) = (q - p) / (p - 1) + 1 := by
      have hsplit : q - 1 = (q - p) + (p - 1) := by omega
      rw [hsplit, Nat.add_div_right _ (by omega : 0 < p - 1)]
    have hle : (q - p) / (p - 1) ≤ q - p := Nat.div_le_self _ _
    omega
  have hsupp : wordSupp w = Aset ∪ Bset := by
    ext P
    simp only [wordSupp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, w]
    by_cases hA : P ∈ Aset
    · simp [hA]
    · by_cases hB : P ∈ Bset
      · simp [hA, hB]
      · simp [hA, hB]
  have hsupp_card : (wordSupp w).card = 2 * q - (q - p) / (p - 1) := by
    rw [hsupp, Finset.card_union_of_disjoint hdisj, hAcard, hBcard]
    have ⟨hdvd_qp, _⟩ := card_sub_dvd_and_h (K := K) (p := p)
    obtain ⟨e, _, he⟩ := FiniteField.card K p
    have hqp : p ≤ q := by dsimp only [q]; rw [he]; exact Nat.le_self_pow (PNat.ne_zero e) p
    have hle : (q - p) / (p - 1) ≤ q := (Nat.div_le_self _ _).trans (by omega)
    omega
  refine ⟨w, ?_, hsupp_card⟩
  -- Prove `IsDualCodeword w` by checking the 3 line types!
  intro L
  let b := lineNormal L
  have hb : b ≠ 0 := lineNormal_ne_zero L
  have hsum_split : (∑ P : Point2 K, if P.1 ≤ L.1 then w P else 0) =
      ((Aset.filter (fun P => P.1 ≤ L.1)).card : ZMod p) -
      ((Bset.filter (fun P => P.1 ≤ L.1)).card : ZMod p) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Aset ∪ Bset))]
    · rw [Finset.sum_union hdisj]
      have hAsum : (∑ P ∈ Aset, if P.1 ≤ L.1 then w P else 0) =
          ((Aset.filter (fun P => P.1 ≤ L.1)).card : ZMod p) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        have : ∀ P ∈ Aset.filter (fun P => P.1 ≤ L.1), w P = 1 := fun P hP => by
          simp [w, (Finset.mem_filter.mp hP).1]
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hBsum : (∑ P ∈ Bset, if P.1 ≤ L.1 then w P else 0) =
          -((Bset.filter (fun P => P.1 ≤ L.1)).card : ZMod p) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        have : ∀ P ∈ Bset.filter (fun P => P.1 ≤ L.1), w P = -1 := fun P hP => by
          have hPB := (Finset.mem_filter.mp hP).1
          have hnotA : P ∉ Aset := Finset.disjoint_right.mp hdisj hPB
          simp [w, hnotA, hPB]
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
      rw [hAsum, hBsum, sub_eq_add_neg]
    · intro P _ hnot
      simp only [Finset.mem_union, not_or] at hnot
      simp [w, hnot.1, hnot.2]
  rw [hsum_split, sub_eq_zero]
  have hinc : ∀ (v : Vec3 K) (hv : v ≠ 0), (mkPoint hv).1 ≤ L.1 ↔ dot3 b v = 0 := by
    intro v hv; rw [← mkLine_lineNormal L]; exact mkPoint_le_mkLine_iff hv hb
  by_cases hb1 : b 1 = 0
  · by_cases hb0 : b 0 = 0
    · -- Case 1: Line at infinity (`b 0 = 0, b 1 = 0, b 2 ≠ 0`): meets `A` in `0`, `B` in all `q - h` points!
      have hb2 : b 2 ≠ 0 := by intro h2; apply hb; ext i; fin_cases i <;> assumption
      have hA0 : Aset.filter (fun P => P.1 ≤ L.1) = ∅ := by
        ext P; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hPA hPL
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hPA
        rw [hinc] at hPL
        simp [dot3, hb0, hb1] at hPL
        exact hb2 hPL
      have hBall : Bset.filter (fun P => P.1 ≤ L.1) = Bset := by
        ext P; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hPB
        rcases Finset.mem_insert.mp hPB with rfl | hI
        · rw [hinc]; simp [dot3, hb0, hb1]
        · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hI
          rw [hinc]; simp [dot3, hb0, hb1]
      rw [hA0, Finset.card_empty, Nat.cast_zero, hBall, hBcard]
      -- Show `p ∣ q - (q - p) / (p - 1)`
      have ⟨hdvd_qp, _⟩ := card_sub_dvd_and_h (K := K) (p := p)
      obtain ⟨e, _, he⟩ := FiniteField.card K p
      have hqp : p ≤ q := by dsimp only [q]; rw [he]; exact Nat.le_self_pow (PNat.ne_zero e) p
      have hpq : p ∣ q := by dsimp only [q]; rw [he]; exact dvd_pow_self p (PNat.ne_zero e)
      have hmul : (p - 1) * (q - (q - p) / (p - 1)) = (p - 2) * q + p := by
        have h1 : (p - 1) * ((q - p) / (p - 1)) = q - p := Nat.mul_div_cancel' hdvd_qp
        have hle : (q - p) / (p - 1) ≤ q := (Nat.div_le_self _ _).trans (by omega)
        zify [show 1 ≤ p by omega, show 2 ≤ p by omega, hqp, hle] at h1 ⊢
        nlinarith
      have hdiv_prod : p ∣ (p - 1) * (q - (q - p) / (p - 1)) := by
        rw [hmul]; exact dvd_add (dvd_mul_of_dvd_right hpq _) (dvd_refl p)
      have hcop : Nat.Coprime p (p - 1) := by
        have : p = (p - 1) + 1 := by omega
        rw [this]; exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
      have hdivB : p ∣ (q - (q - p) / (p - 1)) := hcop.dvd_of_dvd_mul_left hdiv_prod
      exact ((ZMod.natCast_eq_zero_iff _ _).mpr hdivB).symm
    · -- Case 2: Vertical line (`b 1 = 0, b 0 ≠ 0`): meets `A` in 1 point `x = -b 2 / b 0` and `B` in 1 point `ptVert`!
      have hA1 : Aset.filter (fun P => P.1 ≤ L.1) = {ptA (-b 2 / b 0)} := by
        ext P
        simp only [Finset.mem_filter, Aset, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨⟨x, rfl⟩, hPL⟩
          rw [hinc] at hPL
          simp only [dot3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hb1,
            zero_mul, add_zero, mul_one] at hPL
          have hx : x = -b 2 / b 0 := by field_simp [hb0]; linear_combination hPL
          rw [hx]
        · rintro rfl
          refine ⟨⟨-b 2 / b 0, rfl⟩, ?_⟩
          rw [hinc]
          simp only [dot3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hb1,
            zero_mul, add_zero, mul_one]
          field_simp [hb0]; ring
      have hB1 : Bset.filter (fun P => P.1 ≤ L.1) = {ptVert} := by
        ext P
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hPB, hPL⟩
          rcases Finset.mem_insert.mp hPB with rfl | hI
          · rfl
          · exfalso
            obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hI
            rw [hinc] at hPL
            simp [dot3, hb1] at hPL
            exact hb0 hPL
        · rintro rfl
          refine ⟨Finset.mem_insert_self _ _, ?_⟩
          rw [hinc]; simp [dot3, hb1]
      rw [hA1, hB1, Finset.card_singleton, Finset.card_singleton]
  · -- Case 3: Non-vertical affine line (`b 1 ≠ 0`): `m = -b 0 / b 1`, `c = -b 2 / b 1`
    let m : K := -b 0 / b 1
    let c : K := -b 2 / b 1
    -- `ptA x ≤ L ↔ x^p - m * x = c`
    have hA_iff : ∀ x : K, (ptA x).1 ≤ L.1 ↔ x ^ p - m * x = c := by
      intro x; rw [hinc]
      simp only [dot3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one, m, c]
      constructor
      · intro h; field_simp [hb1]; linear_combination h
      · intro h
        have h1 : b 1 * (x ^ p - -b 0 / b 1 * x) = b 1 * (-b 2 / b 1) := congrArg (b 1 * ·) h
        field_simp [hb1] at h1
        linear_combination h1
    let Tmap : K →+ K :=
      { toFun := fun x => x ^ p - m * x
        map_zero' := by simp [zero_pow (by omega : p ≠ 0)]
        map_add' := fun x y => by rw [add_pow_char]; ring }
    have hA_card_eq : (Aset.filter (fun P => P.1 ≤ L.1)).card =
        (Finset.univ.filter (fun x : K => Tmap x = c)).card := by
      have h1 : Aset.filter (fun P => P.1 ≤ L.1) =
          (Finset.univ.filter (fun x : K => Tmap x = c)).image ptA := by
        ext P
        simp only [Finset.mem_filter, Aset, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨x, rfl⟩, hPL⟩; exact ⟨x, (hA_iff x).mp hPL, rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, rfl⟩, (hA_iff x).mpr hx⟩
      rw [h1, Finset.card_image_of_injective _ hAinj]
    -- `B ∩ L`: `ptVert ∉ L` since `b 1 ≠ 0`; `ptInf m' ∈ L ↔ m' = m`
    have hVert_notL : ¬ ptVert.1 ≤ L.1 := by
      rw [hinc]; simp [dot3, hb1]
    have hInf_iff : ∀ m' : K, (ptInf m').1 ≤ L.1 ↔ m' = m := by
      intro m'; rw [hinc]
      simp only [dot3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one,
        mul_zero, add_zero, m]
      constructor
      · intro h; field_simp [hb1]; linear_combination h
      · intro h; rw [h]; field_simp [hb1]; ring
    by_cases hmD : m ∈ Dset
    · -- Case 3a: `m = u^(p - 1) ∈ Dset` (`B ∩ L = ∅`, and `|ker Tmap| = p`, so `|Tmap⁻¹(c)| ∈ {0, p}`)
      have hB0 : Bset.filter (fun P => P.1 ≤ L.1) = ∅ := by
        ext P; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hPB hPL
        rcases Finset.mem_insert.mp hPB with rfl | hI
        · exact hVert_notL hPL
        · obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp hI
          have hmm := (hInf_iff m').mp hPL
          subst hmm
          exact (Finset.mem_sdiff.mp hm').2 hmD
      rw [hB0, Finset.card_empty, Nat.cast_zero, hA_card_eq]
      by_cases hsol : (Finset.univ.filter (fun x : K => Tmap x = c)).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hsol
        have hx₀' : Tmap x₀ = c := (Finset.mem_filter.mp hx₀).2
        -- Fiber is coset `x₀ + ker Tmap`, which has size `p`!
        obtain ⟨u₀, hu₀S, hu₀pow⟩ := Finset.mem_image.mp hmD
        have hu₀ : u₀ ≠ 0 := (Finset.mem_erase.mp hu₀S).1
        have hker_eq : Finset.univ.filter (fun x : K => Tmap x = c) =
            (Finset.univ : Finset (ZMod p)).image (fun a : ZMod p => x₀ + (a.val : K) * u₀) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hx
            have hdiff : Tmap (x - x₀) = 0 := by rw [map_sub, hx, hx₀', sub_self]
            by_cases hxx : x = x₀
            · exact ⟨0, by simp [hxx]⟩
            · have hne : x - x₀ ≠ 0 := sub_ne_zero.mpr hxx
              have hpow : (x - x₀) ^ p = m * (x - x₀) := sub_eq_zero.mp hdiff
              have hpow1 : (x - x₀) ^ (p - 1) = u₀ ^ (p - 1) := by
                apply mul_right_cancel₀ hne
                have : p = (p - 1) + 1 := by omega
                rw [← pow_succ, ← this, hpow, ← hu₀pow]
              have hrat : ((x - x₀) / u₀) ^ (p - 1) = 1 := by
                rw [div_pow, hpow1, div_self (pow_ne_zero _ hu₀)]
              have hfp : ((x - x₀) / u₀) ^ p = (x - x₀) / u₀ := by
                have : p = (p - 1) + 1 := by omega
                rw [this, pow_succ, hrat, one_mul]
              obtain ⟨a, ha⟩ := exists_zmod_of_pow_prime_eq (K := K) (p := p) ((x - x₀) / u₀) hfp
              exact ⟨a, by rw [ha, div_mul_cancel₀ _ hu₀, add_sub_cancel]⟩
          · rintro ⟨a, rfl⟩
            rw [map_add, hx₀']
            have hker : Tmap ((a.val : K) * u₀) = 0 := by
              change ((a.val : K) * u₀) ^ p - m * ((a.val : K) * u₀) = 0
              rw [mul_pow]
              have hap : ((a.val : K)) ^ p = (a.val : K) := zmod_val_cast_pow_prime a
              have hu_pow : u₀ ^ p = m * u₀ := by
                have : p = (p - 1) + 1 := by omega
                rw [this, pow_succ, hu₀pow]
              rw [hap, hu_pow]; ring
            rw [hker, add_zero]
        rw [hker_eq, Finset.card_image_of_injective]
        · rw [Finset.card_univ, ZMod.card, CharP.cast_eq_zero]
        · intro a₁ a₂ heq
          exact zmod_val_cast_injective (K := K) (p := p) (mul_right_cancel₀ hu₀ (add_left_cancel heq))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hsol, Finset.card_empty, Nat.cast_zero]
    · -- Case 3b: `m ∉ Dset`: `B ∩ L = {ptInf m}` (size 1), and `Tmap` is injective hence bijective (size 1)!
      have hB1 : Bset.filter (fun P => P.1 ≤ L.1) = {ptInf m} := by
        ext P
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hPB, hPL⟩
          rcases Finset.mem_insert.mp hPB with rfl | hI
          · exact absurd hPL hVert_notL
          · obtain ⟨m', _, rfl⟩ := Finset.mem_image.mp hI
            rw [(hInf_iff m').mp hPL]
        · rintro rfl
          refine ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨m, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hmD⟩, rfl⟩), (hInf_iff m).mpr rfl⟩
      have hTinj : Function.Injective Tmap := by
        intro x₁ x₂ h
        have h0 : Tmap (x₁ - x₂) = 0 := by rw [map_sub, h, sub_self]
        by_contra hne
        have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
        have hpow : (x₁ - x₂) ^ p = m * (x₁ - x₂) := sub_eq_zero.mp h0
        have hpow1 : (x₁ - x₂) ^ (p - 1) = m := by
          apply mul_right_cancel₀ hsub
          have : p = (p - 1) + 1 := by omega
          rw [← pow_succ, ← this, hpow]
        exact hmD (Finset.mem_image.mpr ⟨x₁ - x₂, Finset.mem_erase.mpr ⟨hsub, Finset.mem_univ _⟩, hpow1⟩)
      have hTbij : Function.Bijective Tmap := (Finite.injective_iff_bijective).mp hTinj
      obtain ⟨x₀, hx₀⟩ := hTbij.2 c
      have hA1 : Finset.univ.filter (fun x : K => Tmap x = c) = {x₀} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => hTinj (h.trans hx₀.symm), fun h => h ▸ hx₀⟩
      rw [hB1, hA_card_eq, hA1, Finset.card_singleton, Finset.card_singleton]

end GraphUpper

end Gnomon.TwoSigns
