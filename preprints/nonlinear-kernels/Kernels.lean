import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Analytic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

open Finset Filter Topology
noncomputable section
namespace Gnomon

/-! Finite dilations and the SiLU kernel. No measure-theoretic input is needed.
All probe coefficients are real. -/
variable {I : Type*} [Fintype I]

/-- Isolate one summand by its decay rate. The test function may be a tail
after subtraction of a known limiting value. -/
theorem isolate {p a : I → ℝ} (hp : Function.Injective p)
    (F : I → ℝ → ℝ) (scale : I → ℝ → ℝ)
    (diag : ∀ i, Tendsto (fun t => scale i t * F i t) atTop (𝓝 1))
    (off : ∀ i j, p i < p j → Tendsto (fun t => scale i t * F j t) atTop (𝓝 0))
    (h : ∀ᶠ t in atTop, ∑ i, a i * F i t = 0) : ∀ i, a i = 0 := by
  classical
  intro x
  by_contra bad
  let s := univ.filter (fun i => a i ≠ 0)
  obtain ⟨m,hm,hmin⟩ := exists_min_image s p ⟨x,mem_filter.mpr ⟨mem_univ _,bad⟩⟩
  let L := fun i => if i = m then a i else (0:ℝ)
  have lim : ∀ i ∈ (univ : Finset I),
      Tendsto (fun t => a i * (scale m t * F i t)) atTop (𝓝 (L i)) := by
    intro i _
    by_cases im : i = m
    · subst i
      simpa [L] using (diag m).const_mul (a m)
    by_cases ai : a i = 0
    · simp [L,im,ai]
    have lt := lt_of_le_of_ne (hmin i (mem_filter.mpr ⟨mem_univ _,ai⟩))
      (fun e => im (hp e.symm))
    simpa [L,im] using (off m i lt).const_mul (a i)
  have fl := tendsto_finsetSum (f := fun i t => a i * (scale m t * F i t)) univ lim
  have hz : Tendsto (fun t => ∑ i, a i * (scale m t * F i t)) atTop (𝓝 0) := by
    apply (tendsto_const_nhds (x := (0:ℝ))).congr'
    filter_upwards [h] with t ht
    calc
      0 = scale m t * ∑ i, a i * F i t := by rw [ht, mul_zero]
      _ = _ := by rw [mul_sum]; apply sum_congr rfl; intros; ring
  have zero : a m = 0 := by simpa [L] using tendsto_nhds_unique fl hz
  exact (mem_filter.mp hm).2 zero

theorem negExp {p : ℝ} (pos : 0 < p) :
    Tendsto (fun t : ℝ => Real.exp (-(p*t))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop pos)

theorem sigTail (u v t : ℝ) :
    Real.exp (u*t) * (1 - Real.sigmoid (v*t)) =
      Real.exp (-((v-u)*t)) / (1 + Real.exp (-(v*t))) := by
  rw [show -((v-u)*t) = u*t + -(v*t) by ring, Real.exp_add, Real.sigmoid_def]
  have h : 0 < 1 + Real.exp (-(v*t)) := by positivity
  field_simp
  ring

theorem sigmoid_independent {p a : I → ℝ} {c : ℝ}
    (hp : Function.Injective p) (pos : ∀ i, 0 < p i)
    (h : ∀ᶠ t in atTop, ∑ i, a i * Real.sigmoid (p i * t) = c) :
    ∀ i, a i = 0 := by
  have lim : Tendsto (fun t => ∑ i, a i * Real.sigmoid (p i * t)) atTop
      (𝓝 (∑ i, a i)) := by
    refine tendsto_finsetSum (f := fun i t => a i * Real.sigmoid (p i * t)) univ ?_
    intro i _
    have ht : Tendsto (fun t : ℝ => Real.sigmoid (p i * t)) atTop (𝓝 1) :=
      Real.tendsto_sigmoid_atTop.comp (tendsto_id.const_mul_atTop (pos i))
    simpa using ht.const_mul (a i)
  have eq : ∑ i, a i = c := tendsto_nhds_unique lim (tendsto_const_nhds.congr' (EventuallyEq.symm h))
  apply isolate hp (fun i t => 1 - Real.sigmoid (p i * t)) (fun i t => Real.exp (p i*t))
  · intro i
    simp only [sigTail,sub_self,zero_mul,neg_zero,Real.exp_zero]
    have hn := (negExp (pos i)).const_add (1:ℝ)
    simpa using hn.inv₀ (by norm_num : (1:ℝ)+0 ≠ 0)
  · intro i j lt
    simp only [sigTail]
    have hd := (negExp (pos j)).const_add (1:ℝ)
    simpa using! (negExp (sub_pos.mpr lt)).div hd (by norm_num : (1:ℝ)+0 ≠ 0)
  · filter_upwards [h] with t ht
    simp only [mul_sub,mul_one,sum_sub_distrib,ht,eq,sub_self]

#print axioms sigmoid_independent

/-- A finite list of nonzero antipodal pairs after merging equal inputs.
Supply zero weight to a missing partner. D is the set of allowed scores
on one representative per pair. Orient these representatives using a
direction with nonzero and pairwise distinct absolute scores. -/
def Silent (D : Set (I → ℝ)) (φ : ℝ → ℝ) (a b : I → ℝ) : Prop :=
  ∀ f ∈ D, ∑ i, (a i * φ (f i) + b i * φ (-f i)) = 0

def Moment (D : Set (I → ℝ)) (a : I → ℝ) : Prop :=
  ∀ f ∈ D, ∑ i, a i * f i = 0

def Separates (D : Set (I → ℝ)) : Prop :=
  ∃ p : I → ℝ, Function.Injective p ∧ (∀ i, 0 < p i) ∧
    ∀ t : ℝ, 0 < t → (fun i => p i * t) ∈ D

def silu (x : ℝ) : ℝ := x * Real.sigmoid x

lemma silu_pair (a b x : ℝ) :
    a * silu x + b * silu (-x) = (a+b)*x*Real.sigmoid x - b*x := by
  unfold silu
  rw [Real.sigmoid_neg]
  ring

variable {D : Set (I → ℝ)} {a b : I → ℝ}

theorem silu_kernel (sep : Separates D) :
    Silent D silu a b ↔ (∀ i, a i + b i = 0) ∧ Moment D a := by
  constructor
  · intro h
    obtain ⟨p,hp,pos,line⟩ := sep
    have van : ∀ᶠ t : ℝ in atTop,
        ∑ i, (a i+b i)*p i*Real.sigmoid (p i*t) = ∑ i, b i*p i := by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show
          ((∑ i, (a i+b i)*p i*Real.sigmoid (p i*t)) - ∑ i, b i*p i)*t = 0 from ?_)).resolve_right ht.ne'
      rw [← sum_sub_distrib, sum_mul]
      refine Eq.trans (sum_congr rfl ?_) (h _ (line t ht))
      intro i _
      rw [silu_pair]
      ring
    have eq : ∀ i, a i+b i = 0 := fun i =>
      (mul_eq_zero.mp (sigmoid_independent (a:=fun j => (a j+b j)*p j) hp pos van i)).resolve_right (pos i).ne'
    refine ⟨eq,?_⟩
    intro f hf
    refine Eq.trans (sum_congr rfl ?_) (h f hf)
    intro i _
    rw [silu_pair,eq i]
    have ei := eq i
    rw [show b i = -a i by linarith]
    ring
  · rintro ⟨eq,m⟩ f hf
    refine Eq.trans (sum_congr rfl ?_) (m f hf)
    intro i _
    rw [silu_pair,eq i]
    have ei := eq i
    rw [show b i = -a i by linarith]
    ring

theorem sigmoid_kernel (sep : Separates D) :
    Silent D Real.sigmoid a b ↔ (∀ i, a i = b i) ∧ (∑ i, b i) = 0 := by
  have expand (f : I → ℝ) :
      ∑ i, (a i * Real.sigmoid (f i) + b i * Real.sigmoid (-f i)) =
      (∑ i, (a i - b i) * Real.sigmoid (f i)) + ∑ i, b i := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [Real.sigmoid_neg]
    ring
  obtain ⟨p,hp,pos,line⟩ := sep
  constructor
  · intro h
    have v : ∀ᶠ t : ℝ in atTop, ∑ i, (a i-b i)*Real.sigmoid (p i*t) = -(∑ i, b i) := by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      exact eq_neg_of_add_eq_zero_left ((expand _).symm.trans (h _ (line t ht)))
    have eq := sigmoid_independent (a:=fun j => a j-b j) hp pos v
    have z := (expand _).symm.trans (h _ (line 1 one_pos))
    exact ⟨fun i => sub_eq_zero.mp (eq i),by simpa [eq] using z⟩
  · rintro ⟨eq,h⟩ f _
    rw [expand]
    simp [eq,h]

#print axioms silu_kernel
#print axioms sigmoid_kernel

/-- Arbitrary multiplier values on positive and negative representatives. -/
def Multiplied (D : Set (I → ℝ)) (φ : ℝ → ℝ) (a b u v : I → ℝ) : Prop :=
  ∀ f ∈ D, ∑ i, (a i * (u i * φ (f i)) + b i * (v i * φ (-f i))) = 0

theorem pullback {φ : ℝ → ℝ} {u v : I → ℝ} :
    Multiplied D φ a b u v ↔ Silent D φ (a*u) (b*v) := by
  simp only [Multiplied,Silent,Pi.mul_apply,mul_assoc]

/-- Residual kernel for an arbitrary collection of extra SiLU families.
A nonzero mass can remain only where *all* multipliers tie. -/
theorem complementary {J : Type*} (sep : Separates D) (u v : J → I → ℝ) :
    (Silent D silu a b ∧ ∀ j, Multiplied D silu a b (u j) (v j)) ↔
    (∀ i, a i + b i = 0) ∧ Moment D a ∧
    (∀ i, a i ≠ 0 → ∀ j, u j i = v j i) ∧ (∀ j, Moment D (a * u j)) := by
  simp only [pullback,silu_kernel sep,Pi.mul_apply]
  constructor
  · rintro ⟨⟨pair,m⟩,g⟩
    refine ⟨pair,m,?_,fun j => (g j).2⟩
    intro i ai j
    apply mul_left_cancel₀ ai
    have e := (g j).1 i
    rw [show b i = -a i by linarith [pair i]] at e
    linarith
  · rintro ⟨pair,m,supp,extra⟩
    refine ⟨⟨pair,m⟩,fun j => ⟨?_,extra j⟩⟩
    intro i
    rw [show b i = -a i by linarith [pair i]]
    by_cases z : a i = 0
    · simp [z]
    rw [supp i z j]
    ring

/-- Odd gating at the base kernel is exactly shortening to the common zero set. -/
theorem odd_kernel {g : I → ℝ} (sep : Separates D) :
    (Silent D silu a b ∧ Multiplied D silu a b g (-g)) ↔
    Silent D silu a b ∧ ∀ i, a i ≠ 0 → g i = 0 := by
  rw [pullback,silu_kernel sep (a:=a*g)]
  constructor
  · rintro ⟨h,pair,_⟩
    refine ⟨h,?_⟩
    intro i ai
    have p := pair i
    simp only [Pi.mul_apply,Pi.neg_apply] at p
    rw [show b i = -a i by linarith [((silu_kernel sep).mp h).1 i]] at p
    exact (mul_eq_zero.mp (show a i*g i = 0 by linarith)).resolve_left ai
  · rintro ⟨h,k⟩
    have ag : a*g = 0 := by
      funext i
      by_cases z : a i = 0
      · simp [z]
      simp [k i z]
    refine ⟨h,?_,?_⟩
    · intro i
      have p := ((silu_kernel sep).mp h).1 i
      rw [ag, Pi.zero_apply, zero_add, Pi.mul_apply,Pi.neg_apply]
      by_cases z : a i = 0
      · rw [show b i = 0 by linarith]; ring
      simp [k i z]
    · rw [ag]
      intro f _
      simp

theorem fixed_complement (sep : Separates D) {g : I → ℝ} (nz : ∀ i, g i ≠ 0)
    (h : Silent D silu a b) (w : Multiplied D silu a b g (-g)) : a = 0 ∧ b = 0 := by
  have supp := ((odd_kernel sep).mp ⟨h,w⟩).2
  have van : ∀ i, a i = 0 := fun i => Classical.byContradiction fun hi => nz i (supp i hi)
  exact ⟨funext van,funext fun i => by simpa [van] using ((silu_kernel sep).mp h).1 i⟩

/-- Independent unbiased factors in the SwiGLU family, with no ungated probes. -/
theorem swiglu_kernel (sep : Separates D) :
    (∀ g ∈ D, Multiplied D silu a b g (-g)) ↔
    (∀ i, a i = b i) ∧ ∀ g ∈ D, Moment D (a*g) := by
  simp only [pullback,silu_kernel sep,Pi.mul_apply,Pi.neg_apply]
  constructor
  · intro h
    refine ⟨?_,fun g hg => (h g hg).2⟩
    intro i
    obtain ⟨p,_,pos,line⟩ := sep
    have e := (h _ (line 1 one_pos)).1 i
    apply mul_right_cancel₀ (pos i).ne'
    linarith
  · rintro ⟨pair,m⟩ g hg
    exact ⟨fun i => by rw [pair]; ring, m g hg⟩

/-- The paired sigmoid and SiLU tests are complementary as well. -/
theorem sigmoid_silu (sep : Separates D) (h : Silent D Real.sigmoid a b)
    (g : Silent D silu a b) : a = 0 ∧ b = 0 := by
  have eq := ((sigmoid_kernel sep).mp h).1
  have opp := ((silu_kernel sep).mp g).1
  constructor <;> funext i <;> simp only [Pi.zero_apply] <;> linarith [eq i,opp i]

#print axioms complementary
#print axioms odd_kernel
#print axioms fixed_complement
#print axioms swiglu_kernel
#print axioms sigmoid_silu

/-! Exact analytic activation theorem, including degree zero. -/

def Invisible (D : Set (I → ℝ)) (φ : ℝ → ℝ) (a : I → ℝ) : Prop :=
  ∀ f ∈ D, ∑ i, a i * φ (f i) = 0

theorem analytic_zero {F : ℝ → ℝ} (af : AnalyticOnNhd ℝ F Set.univ)
    (flat : ∀ n, iteratedDeriv n F 0 = 0) : F = (fun _ => 0) := by
  have z : HasFPowerSeriesAt F (0 : FormalMultilinearSeries ℝ ℝ ℝ) 0 := by
    have h := (af 0 (Set.mem_univ _)).hasFPowerSeriesAt
    have eq : FormalMultilinearSeries.ofScalars ℝ (fun n => iteratedDeriv n F 0 / ↑n.factorial) = 0 := by
      funext n
      simp [FormalMultilinearSeries.ofScalars,flat]
    rw [eq] at h
    exact h
  exact af.eq_of_eventuallyEq analyticOnNhd_const z.eventually_eq_zero

omit [Fintype I] in
lemma rayAnalytic {φ : ℝ → ℝ} (h : AnalyticOnNhd ℝ φ Set.univ)
    (f a : I → ℝ) (t : ℝ) (i : I) :
    AnalyticAt ℝ (fun s => a i * φ (f i * s)) t := by
  apply AnalyticAt.fun_mul analyticAt_const
  exact (h _ (Set.mem_univ _)).fun_comp (analyticAt_const.fun_mul analyticAt_id)

theorem ray_coefficient {φ : ℝ → ℝ} (h : AnalyticOnNhd ℝ φ Set.univ)
    (f a : I → ℝ) (n : ℕ) :
    iteratedDeriv n (fun t => ∑ i, a i * φ (f i * t)) 0 =
      (∑ i, a i * f i ^ n) * iteratedDeriv n φ 0 := by
  have hc : ContDiff ℝ (n : WithTop ℕ∞) φ :=
    contDiff_iff_contDiffAt.mpr fun x => (h x (Set.mem_univ _)).contDiffAt
  rw [iteratedDeriv_fun_sum (f:=fun i t => a i * φ (f i * t))
    (fun i _ => (rayAnalytic h f a 0 i).contDiffAt),sum_mul]
  apply sum_congr rfl
  intro i _
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul hc]
  simp [mul_assoc]

/-- The allowed scores need only be closed under scalar dilation. -/
theorem analytic_kernel {φ : ℝ → ℝ} (h : AnalyticOnNhd ℝ φ Set.univ)
    (scale : ∀ f ∈ D, ∀ t : ℝ, (fun i => f i * t) ∈ D) :
    Invisible D φ a ↔
    ∀ n : ℕ, iteratedDeriv n φ 0 ≠ 0 → ∀ f ∈ D, ∑ i, a i * f i ^ n = 0 := by
  constructor
  · intro van n live f hf
    apply (mul_eq_zero.mp (show (∑ i, a i * f i ^ n) * iteratedDeriv n φ 0 = 0 from ?_)).resolve_right live
    have hv : (fun t => ∑ i, a i * φ (f i * t)) = (fun _ => 0) :=
      funext fun t => van _ (scale f hf t)
    rw [← ray_coefficient h, hv, iteratedDeriv_fun_const_zero]
  · intro moments f hf
    have af : AnalyticOnNhd ℝ (fun t => ∑ i, a i * φ (f i * t)) Set.univ := by
      intro t _
      exact univ.analyticAt_fun_sum (f:=fun i u => a i * φ (f i * u))
        fun i _ => rayAnalytic h f a t i
    have van := analytic_zero af (fun n => by
      rw [ray_coefficient h]
      by_cases z : iteratedDeriv n φ 0 = 0
      · exact mul_eq_zero_of_right _ z
      · exact mul_eq_zero_of_left (moments n z f hf) _)
    simpa using congrFun van 1

#print axioms analytic_kernel

/-! Kink detection. One index per unoriented line. On each side of that line
use the sum of the input masses weighted by their distances from zero. -/

def weak (ε x : ℝ) := (1-ε)*x + ε*max x 0

theorem weak_hom (ε x r : ℝ) (hr : 0 ≤ r) : weak ε (r*x) = r * weak ε x := by
  unfold weak
  rcases le_total 0 x with h|h
  · rw [max_eq_left h,max_eq_left (mul_nonneg hr h)]; ring
  rw [max_eq_right h,max_eq_right (mul_nonpos_of_nonneg_of_nonpos hr h)]
  ring

theorem weak_odd (ε x : ℝ) : weak ε x - weak ε (-x) = (2-ε)*x := by
  unfold weak
  rcases le_total 0 x with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring
  rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
  ring

def Breaks (D : Set (I → ℝ)) : Prop :=
  ∀ i, ∃ f p : I → ℝ, f i = 0 ∧ 0 < p i ∧ (∀ j, j ≠ i → f j ≠ 0) ∧
    ∀ t : ℝ, (fun j => f j + t*p j) ∈ D

lemma step_small (f p : I → ℝ) (i : I) (hf : ∀ j, j ≠ i → f j ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ j, j ≠ i → |t*p j| < |f j| := by
  have all : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, j ≠ i → |t*p j| < |f j| := by
    apply eventually_all.mpr
    intro j
    by_cases ji : j = i
    · exact Eventually.of_forall fun _ h => (h ji).elim
    have h : ContinuousAt (fun t : ℝ => |t*p j|) 0 := by fun_prop
    have v : ∀ᶠ t : ℝ in 𝓝 0, |t*p j| < |f j| :=
      h.eventually_lt continuousAt_const (by simpa using hf j ji)
    exact v.mono fun t ht _ => ht
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  exact (pos.and (all.filter_mono nhdsWithin_le_nhds)).exists

lemma weak_flat (ε x y : ℝ) (h : |y| < |x|) :
    weak ε (x+y) + weak ε (x-y) - 2*weak ε x = 0 := by
  unfold weak
  rcases le_total 0 x with a|a
  · rw [abs_of_nonneg a] at h
    obtain ⟨hl,hr⟩ := abs_lt.mp h
    rw [max_eq_left a,max_eq_left (show 0 ≤ x+y by linarith),
        max_eq_left (show 0 ≤ x-y by linarith)]
    ring
  rw [abs_of_nonpos a] at h
  obtain ⟨hl,hr⟩ := abs_lt.mp h
  rw [max_eq_right a,max_eq_right (show x+y ≤ 0 by linarith),
      max_eq_right (show x-y ≤ 0 by linarith)]
  ring

lemma weak_even (ε y : ℝ) (hy : 0 ≤ y) :
    weak ε y + weak ε (-y) - 2 * weak ε 0 = ε*y := by
  unfold weak
  rw [max_eq_left hy,max_eq_right (neg_nonpos.mpr hy),max_self]
  ring

theorem weak_kernel (hD : Breaks D) {ε : ℝ} (ep : 0 < ε) (le : ε ≤ 1) :
    Silent D (weak ε) a b ↔ (∀ i, a i + b i = 0) ∧ Moment D a := by
  have collapse (eq : ∀ i, a i + b i = 0) (f : I → ℝ) :
      ∑ i, (a i * weak ε (f i) + b i * weak ε (-f i)) =
        (2-ε) * (∑ i, a i * f i) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [show b i = -a i by linarith [eq i]]
    calc
      _ = a i * (weak ε (f i) - weak ε (-f i)) := by ring
      _ = _ := by rw [weak_odd]; ring
  constructor
  · intro h
    have eq : ∀ i, a i + b i = 0 := by
      intro i
      obtain ⟨f,p,z,hp,nz,line⟩ := hD i
      obtain ⟨t,ht,small⟩ := step_small f p i nz
      have val (s : ℝ) := h _ (line s)
      have v := congrArg₂ (fun x y : ℝ => x+y) (val t) (val (-t))
      have e := congrArg₂ (fun x y : ℝ => x-2*y) v (val 0)
      simp only [zero_mul,add_zero,neg_mul,← sub_eq_add_neg,
        ← sum_add_distrib,mul_sum,← sum_sub_distrib] at e
      rw [sum_eq_single_of_mem i (mem_univ i)] at e
      · rw [z] at e
        have w := weak_even ε (t*p i) (mul_pos ht hp).le
        have prod : (a i+b i)*(ε*(t*p i)) = 0 := by
          rw [← w]
          simp only [zero_add,zero_sub,neg_neg,neg_zero] at e ⊢
          nlinarith only [e]
        exact (mul_eq_zero.mp prod).resolve_right (mul_pos ep (mul_pos ht hp)).ne'
      intro j _ ji
      have u := weak_flat ε (f j) (t*p j) (small j ji)
      have w := weak_flat ε (-f j) (t*p j) (by rw [abs_neg]; exact small j ji)
      rw [show -(f j+t*p j) = -f j-t*p j by ring,
          show -(f j-t*p j) = -f j+t*p j by ring]
      have u1 := congrArg (fun x => a j * x) u
      have w1 := congrArg (fun x => b j * x) w
      linarith only [u1,w1]
    refine ⟨eq,fun f hf => ?_⟩
    exact (mul_eq_zero.mp ((collapse eq f).symm.trans (h f hf))).resolve_left (by linarith)
  · rintro ⟨eq,m⟩ f hf
    rw [collapse eq f,m f hf,mul_zero]

#print axioms weak_kernel

/-! Exponential, softmax, tanh, softplus and ELU. -/

def Traces (D : Set (I → ℝ)) : Prop :=
  ∃ p : I → ℝ, Function.Injective p ∧ ∀ t : ℝ, 0 < t → (fun i => p i * t) ∈ D

theorem exp_independent {p : I → ℝ} (inj : Function.Injective p)
    (van : ∀ᶠ t : ℝ in atTop, ∑ i, a i * Real.exp (p i * t) = 0) :
    ∀ i, a i = 0 := by
  apply isolate (p:=fun i => -p i) (neg_injective.comp inj)
    (fun i t => Real.exp (p i*t)) (fun i t => Real.exp (-(p i*t))) _ _ van
  · intro i
    simp [← Real.exp_add]
  · intro i j lt
    have he : (fun t : ℝ => Real.exp (-(p i*t)) * Real.exp (p j*t)) =
        (fun t => Real.exp (-((p i-p j)*t))) := by
      funext t
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he]
    exact negExp (by linarith)

theorem exp_kernel (tr : Traces D) : Invisible D Real.exp a ↔ a = 0 := by
  constructor
  · intro h
    obtain ⟨p,inj,line⟩ := tr
    apply funext
    apply exp_independent (a:=a) inj
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact h _ (line t ht)
  · rintro rfl f _
    simp

theorem softmax_kernel [Nonempty I] (tr : Traces D) :
    (∀ f ∈ D, ∑ i, a i * (Real.exp (f i) / (∑ j, Real.exp (f j))) = 0) ↔ a = 0 := by
  rw [← exp_kernel tr]
  unfold Invisible
  apply forall_congr'
  intro f
  have p : 0 < ∑ i, Real.exp (f i) := sum_pos (fun i _ => Real.exp_pos _) univ_nonempty
  simp only [← mul_div_assoc,← sum_div,div_eq_zero_iff,p.ne',or_false]

lemma tanh_as_sig (x : ℝ) : Real.tanh x = 2 * Real.sigmoid (2*x) - 1 := by
  rw [Real.tanh_eq,Real.sigmoid_def,show -(2*x) = -x-x by ring, Real.exp_sub]
  have a := Real.exp_pos x
  have b := Real.exp_pos (-x)
  have c : 0 < 1 + Real.exp (-x)/Real.exp x := by positivity
  have d : Real.exp x + Real.exp (-x) ≠ 0 := by positivity
  field_simp
  ring

theorem tanh_kernel (sep : Separates D) : Silent D Real.tanh a b ↔ a = b := by
  constructor
  · intro h
    obtain ⟨p,inj,pos,line⟩ := sep
    have v : ∀ᶠ t : ℝ in atTop, ∑ i, (2*(a i-b i))*Real.sigmoid (p i*t) = ∑ i, (a i-b i) := by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      apply sub_eq_zero.mp
      rw [← sum_sub_distrib]
      refine Eq.trans (sum_congr rfl ?_) (h _ (line (t/2) (by positivity)))
      intro i _
      rw [Real.tanh_neg,tanh_as_sig,show 2*(p i*(t/2)) = p i*t by ring]
      ring
    have z := sigmoid_independent (a:=fun i => 2*(a i-b i)) inj pos v
    exact funext fun i => by linarith [z i]
  · rintro rfl f _
    simp [Real.tanh_neg]

def softplus (x : ℝ) := Real.log (1+Real.exp x)

lemma softplus_neg (x : ℝ) : softplus (-x) = softplus x - x := by
  unfold softplus
  rw [Real.exp_neg,show 1+(Real.exp x)⁻¹ = (1+Real.exp x)/Real.exp x by
      have := Real.exp_pos x
      field_simp
      ring,Real.log_div (by positivity) (by positivity),Real.log_exp]

lemma softplus_deriv (x : ℝ) : HasDerivAt softplus (Real.sigmoid x) x := by
  have der := ((Real.hasDerivAt_exp x).const_add 1).log (by positivity)
  have eq : Real.exp x / (1+Real.exp x) = Real.sigmoid x := by
    rw [Real.sigmoid_def,Real.exp_neg]
    have := Real.exp_pos x
    field_simp
    ring
  rw [eq] at der
  exact der

theorem softplus_kernel (sep : Separates D) :
    Silent D softplus a b ↔ (∀ i, a i + b i = 0) ∧ Moment D a := by
  have collapse (eq : ∀ i, a i + b i = 0) (f : I → ℝ) :
      ∑ i, (a i * softplus (f i) + b i * softplus (-f i)) = ∑ i, a i*f i := by
    apply sum_congr rfl
    intro i _
    rw [softplus_neg,show b i = -a i by linarith [eq i]]
    ring
  constructor
  · intro h
    obtain ⟨p,inj,pos,line⟩ := sep
    let F := fun t : ℝ => ∑ i, ((a i+b i)*softplus (p i*t))
    let c := ∑ i, b i * p i
    have ray (t : ℝ) (ht : 0 < t) : F t = c*t := by
      apply sub_eq_zero.mp
      unfold F c
      rw [sum_mul,← sum_sub_distrib]
      refine Eq.trans (sum_congr rfl ?_) (h _ (line t ht))
      intro i _
      rw [softplus_neg]
      ring
    have v : ∀ᶠ t : ℝ in atTop, ∑ i, (a i+b i)*p i*Real.sigmoid (p i*t) = c := by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      have dg : HasDerivAt F (∑ i, (a i+b i)*p i*Real.sigmoid (p i*t)) t := by
        refine HasDerivAt.fun_sum (A:=fun i u => (a i+b i)*softplus (p i*u))
          (A':=fun i => (a i+b i)*p i*Real.sigmoid (p i*t)) ?_
        intro i _
        have dd : HasDerivAt (fun u => p i*u) (p i) t := by
          simpa using (hasDerivAt_id' t).const_mul (p i)
        rw [show (a i+b i)*p i*Real.sigmoid (p i*t) =
            (a i+b i)*(Real.sigmoid (p i*t)*p i) by ring]
        exact ((softplus_deriv _).comp t dd).const_mul _
      have eq : F =ᶠ[𝓝 t] (fun u => c*u) := (eventually_gt_nhds ht).mono ray
      exact dg.unique (eq.hasDerivAt_iff.mpr (by simpa using (hasDerivAt_id' t).const_mul c))
    have eq : ∀ i, a i+b i = 0 := fun i =>
      (mul_eq_zero.mp (sigmoid_independent (a:=fun j => (a j+b j)*p j) inj pos v i)).resolve_right (pos i).ne'
    exact ⟨eq,fun f hf => (collapse eq f).symm.trans (h f hf)⟩
  · rintro ⟨eq,m⟩ f hf
    exact (collapse eq f).trans (m f hf)

#print axioms exp_kernel
#print axioms softmax_kernel
#print axioms tanh_kernel
#print axioms softplus_kernel

def elu (x : ℝ) := if 0 ≤ x then x else Real.exp x - 1

lemma elu_second (a b p t : ℝ) (hp : 0 < p) (ht : 0 < t) :
    let F := fun u => a * elu (p*u) + b * elu (-(p*u))
    b * (Real.exp (-p) - 1)^2 * Real.exp (-p*t) =
      F (t+2) - 2 * F (t+1) + F t := by
  dsimp only [elu]
  have h₁ : 0 < p*(t+1) := by positivity
  have h₂ : 0 < p*(t+2) := by positivity
  simp only [if_pos h₁.le,if_pos h₂.le,if_pos (mul_pos hp ht).le,
    if_neg (not_le.mpr (neg_lt_zero.mpr h₁)),if_neg (not_le.mpr (neg_lt_zero.mpr h₂)),
    if_neg (not_le.mpr (neg_lt_zero.mpr (mul_pos hp ht)))]
  rw [show -(p*(t+2)) = -p*t + -p + -p by ring,
      show -(p*(t+1)) = -p*t + -p by ring,Real.exp_add,Real.exp_add,neg_mul]
  ring

lemma elu_half (sep : Separates D) (h : Silent D elu a b) : b = 0 := by
  obtain ⟨p,inj,pos,line⟩ := sep
  let c := fun i => b i * (Real.exp (-p i) - 1)^2
  have van : ∀ᶠ t : ℝ in atTop, ∑ i, c i * Real.exp (-p i*t) = 0 := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have v (u : ℝ) (hu : 0 < u) := h _ (line u hu)
    have m := congrArg₂ (fun x y : ℝ => x-2*y) (v (t+2) (by positivity)) (v (t+1) (by positivity))
    have e := congrArg₂ (fun x y : ℝ => x+y) m (v t ht)
    simp only [mul_zero, sub_zero, add_zero, mul_sum, ← sum_sub_distrib, ← sum_add_distrib] at e
    refine Eq.trans (sum_congr rfl ?_) e
    intro i _
    exact elu_second _ _ _ _ (pos i) ht
  have z := exp_independent (a:=c) (p:=fun i => -p i) (neg_injective.comp inj) van
  funext i
  have ne : Real.exp (-p i) ≠ 1 := (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (pos i))).ne
  exact (mul_eq_zero.mp (z i)).resolve_right (pow_ne_zero 2 (sub_ne_zero.mpr ne))

theorem elu_kernel (sep : Separates D) (neg : ∀ f ∈ D, -f ∈ D) :
    Silent D elu a b ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    refine ⟨elu_half (a:=b) sep ?_,elu_half sep h⟩
    intro f hf
    simpa only [Pi.neg_apply,neg_neg,add_comm] using h _ (neg _ hf)
  · rintro ⟨rfl,rfl⟩ f _
    simp

#print axioms elu_kernel

/-! Exact GELU is parameterized by the two normal CDF identities used below.
There is no special axiom for a CDF. -/

lemma gaussian_independent {p : I → ℝ} (inj : Function.Injective p) (pos : ∀ i, 0 < p i)
    {F : ℝ → ℝ} {κ : ℝ} (nz : κ ≠ 0)
    (der : ∀ x, HasDerivAt F (κ*Real.exp (-(x^2)/2)) x)
    {c : ℝ} (van : ∀ t : ℝ, 0 < t → ∑ i, a i * F (p i * t) = c) : ∀ i, a i = 0 := by
  let q := fun i => -(p i ^ 2)/2
  have qi : Function.Injective q := by
    intro i j h
    unfold q at h
    apply inj
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show (p i-p j)*(p i+p j) = 0 by nlinarith only [h])).resolve_right
      (add_pos (pos i) (pos j)).ne'
  let G := fun t : ℝ => ∑ i, a i * F (p i * t)
  have diff (t : ℝ) (ht : 0 < t) :
      ∑ i, (a i*κ*p i)*Real.exp (q i*t^2) = 0 := by
    have dg : HasDerivAt G (∑ i, (a i*κ*p i)*Real.exp (q i*t^2)) t := by
      refine HasDerivAt.fun_sum (A:=fun i u => a i * F (p i*u))
        (A':=fun i => (a i*κ*p i)*Real.exp (q i*t^2)) ?_
      intro i _
      have dd : HasDerivAt (fun u => p i*u) (p i) t := by
        simpa using (hasDerivAt_id' t).const_mul (p i)
      rw [show q i*t^2 = -((p i*t)^2)/2 by unfold q; ring,
          show a i*κ*p i*Real.exp (-((p i*t)^2)/2) =
            a i*(κ*Real.exp (-((p i*t)^2)/2)*p i) by ring]
      exact ((der _).comp t dd).const_mul _
    have eq : G =ᶠ[𝓝 t] (fun _ => c) := (eventually_gt_nhds ht).mono van
    exact dg.unique (eq.hasDerivAt_iff.mpr (hasDerivAt_const _ _))
  have v : ∀ᶠ t : ℝ in atTop, ∑ i, (a i*κ*p i)*Real.exp (q i*t) = 0 := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    simpa only [Real.sq_sqrt ht.le] using diff _ (Real.sqrt_pos.mpr ht)
  have z := exp_independent (a:=fun i => a i*κ*p i) qi v
  exact fun i => (mul_eq_zero.mp ((mul_eq_zero.mp (z i)).resolve_right (pos i).ne')).resolve_right nz

def gelu (F : ℝ → ℝ) (x : ℝ) := x * F x

theorem gelu_kernel (sep : Separates D) {F : ℝ → ℝ} {κ : ℝ} (nz : κ ≠ 0)
    (symm : ∀ x, F (-x) = 1-F x)
    (der : ∀ x, HasDerivAt F (κ*Real.exp (-(x^2)/2)) x) :
    Silent D (gelu F) a b ↔ (∀ i, a i + b i = 0) ∧ Moment D a := by
  have pair (x y z : ℝ) :
      x*gelu F z + y*gelu F (-z) = (x+y)*z*F z - y*z := by
    unfold gelu
    rw [symm]
    ring
  have collapse (eq : ∀ i, a i+b i = 0) (f : I → ℝ) :
      ∑ i, (a i*gelu F (f i) + b i*gelu F (-f i)) = ∑ i, a i*f i := by
    apply sum_congr rfl
    intro i _
    rw [pair,eq i,show b i = -a i by linarith [eq i]]
    ring
  constructor
  · intro h
    obtain ⟨p,hp,pos,line⟩ := sep
    have van : ∀ t : ℝ, 0 < t →
        ∑ i, (a i+b i)*p i*F (p i*t) = ∑ i, b i*p i := by
      intro t ht
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show
          ((∑ i, (a i+b i)*p i*F (p i*t)) - ∑ i, b i*p i)*t = 0 from ?_)).resolve_right ht.ne'
      rw [← sum_sub_distrib, sum_mul]
      refine Eq.trans (sum_congr rfl ?_) (h _ (line t ht))
      intro i _
      rw [pair]
      ring
    have z := gaussian_independent (a:=fun j => (a j+b j)*p j) hp pos nz der van
    have eq := fun i => (mul_eq_zero.mp (z i)).resolve_right (pos i).ne'
    exact ⟨eq,fun f hf => (collapse eq f).symm.trans (h f hf)⟩
  · rintro ⟨eq,m⟩ f hf
    exact (collapse eq f).trans (m f hf)

theorem geglu_kernel (sep : Separates D) {F : ℝ → ℝ} {κ : ℝ} (nz : κ ≠ 0)
    (symm : ∀ x, F (-x) = 1-F x)
    (der : ∀ x, HasDerivAt F (κ*Real.exp (-(x^2)/2)) x) :
    (∀ g ∈ D, Multiplied D (gelu F) a b g (-g)) ↔
    (∀ i, a i = b i) ∧ ∀ g ∈ D, Moment D (a*g) := by
  rw [← swiglu_kernel sep]
  simp only [pullback,gelu_kernel sep nz symm der,silu_kernel sep]

#print axioms gelu_kernel
#print axioms geglu_kernel

end Gnomon
