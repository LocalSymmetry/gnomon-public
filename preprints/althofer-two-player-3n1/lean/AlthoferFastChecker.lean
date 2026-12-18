/-
  AlthoferFastChecker.lean — Bit-Packed Pure-Kernel Refutation Verifier
  for Universal min(D) Exclusions in the Althöfer Two-Player 3n ± 1 Game.

  Packs vertex outcome bitmasks (base-8 Nat) and edge indices (base-128^3 Nat)
  so Lean 4's GMP-accelerated C++ kernel evaluates every RefTree step in O(1)
  arithmetic instead of O(V) List.set / List.getElem? traversals (~10x faster!).

  Zero external dependencies beyond AlthoferCertChecker.lean (pure Lean 4.36.0 Init).
  Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

import AlthoferCertChecker

namespace AlthoferFast

open AlthoferGame AlthoferCert

-- ============================================================================
-- SECTION 1: Base-8 Packed Vertex Masks in a Single Nat
-- ============================================================================

def getM (ms i : Nat) : Nat := (ms / 8 ^ i) % 8

def setM (ms i v : Nat) : Nat :=
  let p := 8 ^ i
  ms - ((ms / p) % 8) * p + (v % 8) * p

private theorem ms_decomp_8 (ms i : Nat) :
    ms = (ms / (8 * 8 ^ i)) * (8 * 8 ^ i) + ((ms / 8 ^ i) % 8) * 8 ^ i + ms % 8 ^ i := by
  have h1 : (ms / 8 ^ i) * 8 ^ i + ms % 8 ^ i = ms := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod ms (8 ^ i)
  have h2 : 8 * (ms / 8 ^ i / 8) + (ms / 8 ^ i) % 8 = ms / 8 ^ i :=
    Nat.div_add_mod (ms / 8 ^ i) 8
  have h3 : ms / 8 ^ i / 8 = ms / (8 * 8 ^ i) := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
  have h4 : (8 * (ms / (8 * 8 ^ i))) * 8 ^ i = (ms / (8 * 8 ^ i)) * (8 * 8 ^ i) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm]
  have h5 : (ms / 8 ^ i) * 8 ^ i =
      (ms / (8 * 8 ^ i)) * (8 * 8 ^ i) + ((ms / 8 ^ i) % 8) * 8 ^ i := by
    conv => lhs; rw [← h2, h3]
    rw [Nat.add_mul, h4]
  omega

private theorem setM_decomp (ms i v : Nat) :
    setM ms i v = (ms / (8 * 8 ^ i)) * (8 * 8 ^ i) + (v % 8) * 8 ^ i + ms % 8 ^ i := by
  unfold setM
  dsimp only
  have h := ms_decomp_8 ms i
  omega

theorem getM_setM_eq (ms i v : Nat) (hv : v < 8) :
    getM (setM ms i v) i = v := by
  unfold getM
  rw [setM_decomp]
  have hp : 8 ^ i > 0 := Nat.pow_pos (by omega)
  have hmod_lt : ms % 8 ^ i < 8 ^ i := Nat.mod_lt ms hp
  have hv_mod : v % 8 = v := Nat.mod_eq_of_lt hv
  rw [hv_mod]
  have hrewrite :
      (ms / (8 * 8 ^ i)) * (8 * 8 ^ i) + v * 8 ^ i + ms % 8 ^ i =
        ms % 8 ^ i + ((ms / (8 * 8 ^ i)) * 8 + v) * 8 ^ i := by
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  rw [hrewrite, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hmod_lt]
  omega

private theorem mod_mul_div_eq (x q : Nat) (hq : q > 0) :
    (x % (8 * q)) / q = (x / q) % 8 := by
  have h1 : (x / (8 * q)) * (8 * q) + x % (8 * q) = x := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod x (8 * q)
  have hlt : x % (8 * q) < 8 * q := Nat.mod_lt x (by omega)
  have hdiv_lt : (x % (8 * q)) / q < 8 := (Nat.div_lt_iff_lt_mul hq).mpr hlt
  have hdiv : x / q = (x / (8 * q)) * 8 + (x % (8 * q)) / q := by
    conv => lhs; rw [← h1]
    have hrew : (x / (8 * q)) * (8 * q) + x % (8 * q) =
        x % (8 * q) + ((x / (8 * q)) * 8) * q := by
      rw [Nat.mul_assoc]; omega
    rw [hrew, Nat.add_mul_div_right _ _ hq]
    omega
  rw [hdiv, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hdiv_lt]

private theorem mul_reassoc_4 (a b c : Nat) :
    a * (8 * (b * c)) = (a * (8 * c)) * b := by
  calc a * (8 * (b * c))
      = a * (8 * (c * b)) := by rw [Nat.mul_comm b c]
    _ = a * ((8 * c) * b) := by rw [← Nat.mul_assoc 8 c b]
    _ = (a * (8 * c)) * b := by rw [← Nat.mul_assoc]

theorem getM_setM_ne (ms i j v : Nat) (hne : i ≠ j) :
    getM (setM ms i v) j = getM ms j := by
  by_cases hlt : i < j
  · obtain ⟨d, hd⟩ : ∃ d, j = (i + 1) + d := ⟨j - (i + 1), by omega⟩
    have hp : 8 ^ i > 0 := Nat.pow_pos (by omega)
    have hpow : 8 ^ j = (8 * 8 ^ i) * 8 ^ d := by
      rw [hd, Nat.pow_add, Nat.pow_succ, Nat.mul_comm (8 ^ i) 8]
    have hrem_set : (v % 8) * 8 ^ i + ms % 8 ^ i < 8 * 8 ^ i := by
      have h1 : v % 8 ≤ 7 := by omega
      have h2 : (v % 8) * 8 ^ i ≤ 7 * 8 ^ i := Nat.mul_le_mul_right (8 ^ i) h1
      have h3 : ms % 8 ^ i < 8 ^ i := Nat.mod_lt ms hp
      omega
    have hdiv_eq : setM ms i v / (8 * 8 ^ i) = ms / (8 * 8 ^ i) := by
      rw [setM_decomp]
      have hrew : (ms / (8 * 8 ^ i)) * (8 * 8 ^ i) + (v % 8) * 8 ^ i + ms % 8 ^ i =
          ((v % 8) * 8 ^ i + ms % 8 ^ i) + (ms / (8 * 8 ^ i)) * (8 * 8 ^ i) := by omega
      rw [hrew, Nat.add_mul_div_right _ _ (by omega : 8 * 8 ^ i > 0),
          Nat.div_eq_of_lt hrem_set]
      omega
    unfold getM
    rw [hpow, ← Nat.div_div_eq_div_mul (setM ms i v) (8 * 8 ^ i) (8 ^ d),
        ← Nat.div_div_eq_div_mul ms (8 * 8 ^ i) (8 ^ d), hdiv_eq]
  · obtain ⟨d, hd⟩ : ∃ d, i = (j + 1) + d := ⟨i - (j + 1), by omega⟩
    have hq : 8 ^ j > 0 := Nat.pow_pos (by omega)
    have hpow : 8 ^ i = (8 * 8 ^ j) * 8 ^ d := by
      rw [hd, Nat.pow_add, Nat.pow_succ, Nat.mul_comm (8 ^ j) 8]
    have hmod_eq : setM ms i v % (8 * 8 ^ j) = ms % (8 * 8 ^ j) := by
      have hdvd : ∃ K, setM ms i v = ms % 8 ^ i + K * (8 * 8 ^ j) := by
        refine ⟨(ms / (8 * 8 ^ i)) * (8 * 8 ^ d) + (v % 8) * 8 ^ d, ?_⟩
        rw [setM_decomp, hpow]
        have ha := mul_reassoc_4 (ms / (8 * ((8 * 8 ^ j) * 8 ^ d))) (8 * 8 ^ j) (8 ^ d)
        have hb : (v % 8) * ((8 * 8 ^ j) * 8 ^ d) = (v % 8) * 8 ^ d * (8 * 8 ^ j) := by
          rw [Nat.mul_comm (8 * 8 ^ j) (8 ^ d), Nat.mul_assoc]
        rw [Nat.add_mul, ← ha, ← hb]
        omega
      have hdvd2 : ∃ K2, ms = ms % 8 ^ i + K2 * (8 * 8 ^ j) := by
        refine ⟨(ms / (8 * 8 ^ i)) * (8 * 8 ^ d) + ((ms / 8 ^ i) % 8) * 8 ^ d, ?_⟩
        conv => lhs; rw [ms_decomp_8 ms i]
        rw [hpow]
        have ha := mul_reassoc_4 (ms / (8 * ((8 * 8 ^ j) * 8 ^ d))) (8 * 8 ^ j) (8 ^ d)
        have hb : ((ms / ((8 * 8 ^ j) * 8 ^ d)) % 8) * ((8 * 8 ^ j) * 8 ^ d) =
            ((ms / ((8 * 8 ^ j) * 8 ^ d)) % 8) * 8 ^ d * (8 * 8 ^ j) := by
          rw [Nat.mul_comm (8 * 8 ^ j) (8 ^ d), Nat.mul_assoc]
        rw [Nat.add_mul, ← ha, ← hb]
        omega
      rcases hdvd with ⟨K, hK⟩
      rcases hdvd2 with ⟨K2, hK2⟩
      rw [hK, Nat.add_mul_mod_self_right]
      conv => rhs; rw [hK2, Nat.add_mul_mod_self_right]
    unfold getM
    rw [← mod_mul_div_eq _ _ hq, ← mod_mul_div_eq _ _ hq, hmod_eq]

def packMasks : List Nat → Nat
  | [] => 0
  | x :: xs => (x % 8) + 8 * packMasks xs

theorem getM_packMasks (ms : List Nat) (i : Nat) (hi : i < ms.length) :
    getM (packMasks ms) i = ms[i] % 8 := by
  induction ms generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [packMasks, getM, Nat.pow_zero, Nat.div_one, List.getElem_cons_zero]
      omega
    | succ i' =>
      simp only [packMasks, getM, List.getElem_cons_succ]
      have hpow : 8 ^ (i' + 1) = 8 * 8 ^ i' := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, ← Nat.div_div_eq_div_mul]
      have hdiv : (x % 8 + 8 * packMasks xs) / 8 = packMasks xs := by
        rw [Nat.mul_comm 8, Nat.add_mul_div_right _ _ (by omega : 8 > 0)]
        have : x % 8 / 8 = 0 := Nat.div_eq_of_lt (by omega)
        omega
      rw [hdiv]
      exact ih i' (by simp at hi; omega)

-- ============================================================================
-- SECTION 2: Base-128^3 Packed Edges in a Single Nat
-- ============================================================================

def edgeFits (e : EdgeSpec) : Bool :=
  (e.p < 128) && (e.gIdx < 128) &&
  (match e.sIdx with | none => true | some si => si < 127)

def packEdge (e : EdgeSpec) : Nat :=
  let s := match e.sIdx with | none => 0 | some si => si + 1
  e.p + 128 * (e.gIdx + 128 * s)

theorem packEdge_lt {e : EdgeSpec} (h : edgeFits e = true) :
    packEdge e < 2097152 := by
  unfold edgeFits at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hp, hg⟩, hs⟩
  unfold packEdge; dsimp only
  cases hsi : e.sIdx with
  | none => dsimp only; omega
  | some si =>
    simp only [hsi, decide_eq_true_eq] at hs
    dsimp only; omega

def packEdges : List EdgeSpec → Nat
  | [] => 0
  | e :: es => packEdge e + 2097152 * packEdges es

theorem getPackedEdge_eq (es : List EdgeSpec) (hfits : ∀ e ∈ es, edgeFits e = true)
    (ei : Nat) (hei : ei < es.length) :
    (packEdges es / 2097152 ^ ei) % 2097152 = packEdge es[ei] := by
  induction es generalizing ei with
  | nil => simp at hei
  | cons e rest ih =>
    have he_lt : packEdge e < 2097152 := packEdge_lt (hfits e (by simp))
    cases ei with
    | zero =>
      simp only [packEdges, Nat.pow_zero, Nat.div_one, List.getElem_cons_zero]
      rw [Nat.mul_comm 2097152, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt he_lt]
    | succ ei' =>
      simp only [packEdges, List.getElem_cons_succ]
      have hpow : 2097152 ^ (ei' + 1) = 2097152 * 2097152 ^ ei' := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, ← Nat.div_div_eq_div_mul]
      have hdiv : (packEdge e + 2097152 * packEdges rest) / 2097152 = packEdges rest := by
        rw [Nat.mul_comm 2097152, Nat.add_mul_div_right _ _ (by omega : 2097152 > 0),
            Nat.div_eq_of_lt he_lt]
        omega
      rw [hdiv]
      exact ih (fun x hx => hfits x (by simp [hx])) ei' (by simp at hei; omega)

-- ============================================================================
-- SECTION 3: Fast Bit-Packed RefTree Checker & Soundness Theorem
-- ============================================================================

def applyEdgeFast (pe ms : Nat) : Nat :=
  let p := pe % 128
  let r1 := pe / 128
  let g := r1 % 128
  let s := r1 / 128
  let mp := getM ms p
  let m1 := if s == 0 then 7 else getM ms (s - 1)
  let m2 := getM ms g
  let (np, n1, n2) := propTriple mp m1 m2
  let ms1 := setM ms p np
  let ms2 := if s == 0 then ms1 else setM ms1 (s - 1) n1
  setM ms2 g n2

def checkRefFast (nv ne pes ms : Nat) : RefTree → Bool
  | .contra u => (u < nv) && (getM ms u == 0)
  | .step ei next =>
    if ei < ne then
      let pe := (pes / 2097152 ^ ei) % 2097152
      checkRefFast nv ne pes (applyEdgeFast pe ms) next
    else false
  | .split u tW tL tD =>
    if u < nv then
      let mu := getM ms u
      let okW := (!hasW mu) || checkRefFast nv ne pes (setM ms u 1) tW
      let okL := (!hasL mu) || checkRefFast nv ne pes (setM ms u 2) tL
      let okD := (!hasD mu) || checkRefFast nv ne pes (setM ms u 4) tD
      okW && okL && okD
    else false

def AllSatN (M : AlthoferModel) (verts : List (Nat × Nat)) (k : Nat) (ms : Nat) : Prop :=
  ∀ i, i < verts.length → satMask (M.val (evalVert verts k i)) (getM ms i)

theorem setM_AllSatN {M : AlthoferModel} {verts : List (Nat × Nat)} {k ms : Nat}
    (hsat : AllSatN M verts k ms) {u v : Nat} (hv : v < 8)
    (hu : satMask (M.val (evalVert verts k u)) v) :
    AllSatN M verts k (setM ms u v) := by
  intro i hi
  by_cases heq : u = i
  · subst heq
    rw [getM_setM_eq ms u v hv]
    exact hu
  · rw [getM_setM_ne ms u i v heq]
    exact hsat i hi

private theorem propTriple_lt8 (mp m1 m2 : Nat) :
    (propTriple mp m1 m2).1 < 8 ∧
    (propTriple mp m1 m2).2.1 < 8 ∧
    (propTriple mp m1 m2).2.2 < 8 := by
  unfold propTriple
  dsimp only
  have hmk : ∀ a b c : Bool,
      ((if a then 1 else 0) + (if b then 2 else 0) + (if c then 4 else 0)) < 8 := by
    intro a b c; cases a <;> cases b <;> cases c <;> decide
  exact ⟨hmk _ _ _, hmk _ _ _, hmk _ _ _⟩

theorem applyEdgeFast_AllSatN {M : AlthoferModel} {verts : List (Nat × Nat)} {k : Nat} (hk : k ≥ 1)
    {ms : Nat} {e : EdgeSpec} (he : checkEdge verts e = true) (hfit : edgeFits e = true)
    (hsat : AllSatN M verts k ms) :
    AllSatN M verts k (applyEdgeFast (packEdge e) ms) := by
  rcases checkEdge_sound he k hk with ⟨ap, bp, ag, bg, hp, hg, hodd, hge, hG_eq, hS_eq⟩
  have hfit' := hfit
  unfold edgeFits at hfit'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfit'
  rcases hfit' with ⟨⟨hp128, hg128⟩, hs127⟩
  have hp_lt : e.p < verts.length := by
    cases hlt : decide (e.p < verts.length)
    · simp only [decide_eq_false_iff_not] at hlt
      rw [List.getElem?_eq_none (by omega)] at hp; cases hp
    · exact decide_eq_true_eq.mp hlt
  have hg_lt : e.gIdx < verts.length := by
    cases hlt : decide (e.gIdx < verts.length)
    · simp only [decide_eq_false_iff_not] at hlt
      rw [List.getElem?_eq_none (by omega)] at hg; cases hg
    · exact decide_eq_true_eq.mp hlt
  have hv_p : evalVert verts k e.p = ap * k + bp := by simp [evalVert, hp]
  have hv_g : evalVert verts k e.gIdx = ag * k + bg := by simp [evalVert, hg]
  have hsat_p : satMask (M.val (ap * k + bp)) (getM ms e.p) := by
    rw [← hv_p]; exact hsat e.p hp_lt
  have hsat_g : satMask (M.val (G_alt (ap * k + bp))) (getM ms e.gIdx) := by
    rw [hG_eq, ← hv_g]; exact hsat e.gIdx hg_lt
  have hpe_p : packEdge e % 128 = e.p := by
    unfold packEdge; dsimp only; omega
  have hpe_g : (packEdge e / 128) % 128 = e.gIdx := by
    unfold packEdge; dsimp only; omega
  have hpe_s : packEdge e / 128 / 128 = match e.sIdx with | none => 0 | some si => si + 1 := by
    unfold packEdge; dsimp only
    cases hsi : e.sIdx <;> dsimp only <;> omega
  unfold applyEdgeFast
  simp only [hpe_p, hpe_g, hpe_s]
  cases hsi : e.sIdx with
  | none =>
    simp only [beq_self_eq_true, ↓reduceIte]
    have hsat_s : satMask (M.val (S_alt (ap * k + bp))) 7 := satMask_seven _
    have hprop := propTriple_sound
      (M.ax_W (ap * k + bp) hodd hge)
      (M.ax_L (ap * k + bp) hodd hge)
      (M.ax_D (ap * k + bp) hodd hge)
      hsat_p hsat_s hsat_g
    have hlt8 := propTriple_lt8 (getM ms e.p) 7 (getM ms e.gIdx)
    have h1 : AllSatN M verts k (setM ms e.p (propTriple (getM ms e.p) 7 (getM ms e.gIdx)).1) := by
      apply setM_AllSatN hsat hlt8.1
      rw [hv_p]; exact hprop.1
    apply setM_AllSatN h1 hlt8.2.2
    rw [hv_g, ← hG_eq]; exact hprop.2.2
  | some si =>
    have hne0 : ((si + 1) == 0) = false := by simp
    have hsub : si + 1 - 1 = si := by omega
    simp only [hne0, Bool.false_eq_true, ↓reduceIte, hsub]
    rcases hS_eq si hsi with ⟨as_, bs_, hvs, hSeq⟩
    have hsi_lt : si < verts.length := by
      cases hlt : decide (si < verts.length)
      · simp only [decide_eq_false_iff_not] at hlt
        rw [List.getElem?_eq_none (by omega)] at hvs; cases hvs
      · exact decide_eq_true_eq.mp hlt
    have hv_s : evalVert verts k si = as_ * k + bs_ := by simp [evalVert, hvs]
    have hsat_s : satMask (M.val (S_alt (ap * k + bp))) (getM ms si) := by
      rw [hSeq, ← hv_s]; exact hsat si hsi_lt
    have hprop := propTriple_sound
      (M.ax_W (ap * k + bp) hodd hge)
      (M.ax_L (ap * k + bp) hodd hge)
      (M.ax_D (ap * k + bp) hodd hge)
      hsat_p hsat_s hsat_g
    have hlt8 := propTriple_lt8 (getM ms e.p) (getM ms si) (getM ms e.gIdx)
    have h1 := setM_AllSatN hsat hlt8.1 (by rw [hv_p]; exact hprop.1)
    have h2 := setM_AllSatN h1 hlt8.2.1 (by rw [hv_s, ← hSeq]; exact hprop.2.1)
    apply setM_AllSatN h2 hlt8.2.2
    rw [hv_g, ← hG_eq]; exact hprop.2.2

theorem checkRefFast_sound {M : AlthoferModel} {verts : List (Nat × Nat)} {edges : List EdgeSpec}
    {k : Nat} (hk : k ≥ 1)
    (hedges : ∀ e ∈ edges, checkEdge verts e = true)
    (hfits : ∀ e ∈ edges, edgeFits e = true)
    (t : RefTree) :
    ∀ ms, AllSatN M verts k ms →
      checkRefFast verts.length edges.length (packEdges edges) ms t = true → False := by
  induction t with
  | contra u =>
    intro ms hsat hchk
    simp only [checkRefFast, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨hu, hm0⟩
    have := hsat u hu
    rw [hm0] at this
    exact satMask_zero _ this
  | step ei next ih =>
    intro ms hsat hchk
    unfold checkRefFast at hchk
    split at hchk
    · rename_i hei
      have hpe := getPackedEdge_eq edges hfits ei hei
      rw [hpe] at hchk
      have hmem : edges[ei] ∈ edges := List.getElem_mem hei
      have hsat' := applyEdgeFast_AllSatN hk (hedges _ hmem) (hfits _ hmem) hsat
      exact ih _ hsat' hchk
    · simp at hchk
  | split u tW tL tD ihW ihL ihD =>
    intro ms hsat hchk
    unfold checkRefFast at hchk
    split at hchk
    · rename_i hu
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hchk
      rcases hchk with ⟨⟨hW, hL⟩, hD⟩
      have hsu := hsat u hu
      cases hval : M.val (evalVert verts k u)
      · rw [hval] at hsu
        simp only [satMask] at hsu
        rcases hW with hno | hyes
        · rw [hsu] at hno; cases hno
        · have hsat' := setM_AllSatN hsat (by omega : 1 < 8) (by rw [hval]; exact satMask_singleton_W)
          exact ihW _ hsat' hyes
      · rw [hval] at hsu
        simp only [satMask] at hsu
        rcases hL with hno | hyes
        · rw [hsu] at hno; cases hno
        · have hsat' := setM_AllSatN hsat (by omega : 2 < 8) (by rw [hval]; exact satMask_singleton_L)
          exact ihL _ hsat' hyes
      · rw [hval] at hsu
        simp only [satMask] at hsu
        rcases hD with hno | hyes
        · rw [hsu] at hno; cases hno
        · have hsat' := setM_AllSatN hsat (by omega : 4 < 8) (by rw [hval]; exact satMask_singleton_D)
          exact ihD _ hsat' hyes
    · simp at hchk

-- ============================================================================
-- SECTION 4: Fast Top-Level Certificate & CoverTree Verifier + Soundness
-- ============================================================================

def verifyCertFast (c : MinDCert) : Bool :=
  let A0 := 2 ^ c.m
  let rootOk :=
    match c.verts with
    | (a0, b0) :: _ => (a0 == A0) && (b0 == c.r)
    | [] => false
  let edgesOk := c.edges.all (fun e => edgeFits e && checkEdge c.verts e)
  let ms0 := packMasks (initMasksAux A0 c.r 0 c.verts)
  rootOk && edgesOk && checkRefFast c.verts.length c.edges.length (packEdges c.edges) ms0 c.proof

theorem verifyCertFast_sound (c : MinDCert) (h : verifyCertFast c = true) :
    ∀ (M : AlthoferModel) (k : Nat), k ≥ 1 → ¬ isMinD M (2 ^ c.m * k + c.r) := by
  intro M k hk ⟨hD, hmin⟩
  unfold verifyCertFast at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hroot, hedges⟩, htree⟩
  cases hvs : c.verts with
  | nil => simp [hvs] at hroot
  | cons v0 rest =>
    rcases v0 with ⟨a0, b0⟩
    simp only [hvs, Bool.and_eq_true, beq_iff_eq] at hroot
    rcases hroot with ⟨ha0, hb0⟩
    subst ha0; subst hb0
    have hall : ∀ e ∈ c.edges, edgeFits e = true ∧ checkEdge c.verts e = true := by
      intro e he
      have := (List.all_eq_true.mp hedges) e he
      simp only [Bool.and_eq_true] at this
      exact this
    have hfits : ∀ e ∈ c.edges, edgeFits e = true := fun e he => (hall e he).1
    have hedges' : ∀ e ∈ c.edges, checkEdge c.verts e = true := fun e he => (hall e he).2
    have hlen0 : (initMasksAux (2 ^ c.m) c.r 0 c.verts).length = c.verts.length :=
      initMasksAux_length _ _ _ _
    have hsat0 : AllSatN M c.verts k (packMasks (initMasksAux (2 ^ c.m) c.r 0 c.verts)) := by
      intro i hi
      have hi_m : i < (initMasksAux (2 ^ c.m) c.r 0 c.verts).length := by omega
      rw [getM_packMasks _ i hi_m]
      cases i with
      | zero =>
        simp only [hvs, initMasksAux, evalVert, List.getElem_cons_zero, List.getElem?_cons_zero]
        exact satMask_four_of_D hD
      | succ i' =>
        have hi' : i' < rest.length := by simp [hvs] at hi; omega
        have hget := initMasksAux_get_pos (2 ^ c.m) c.r 0 rest i' hi'
        have hidx : (initMasksAux (2 ^ c.m) c.r 0 c.verts)[i' + 1] =
            (initMasksAux (2 ^ c.m) c.r 1 rest)[i']'(by rw [initMasksAux_length]; exact hi') := by
          simp [hvs, initMasksAux]
        have hget2 : getMask (initMasksAux (2 ^ c.m) c.r 1 rest) i' =
            (initMasksAux (2 ^ c.m) c.r 1 rest)[i']'(by rw [initMasksAux_length]; exact hi') := by
          unfold getMask
          rw [List.getElem?_eq_getElem (by rw [initMasksAux_length]; exact hi')]
        rw [hidx, ← hget2, hget]
        have hev : evalVert c.verts k (i' + 1) = rest[i'].1 * k + rest[i'].2 := by
          simp [hvs, evalVert, List.getElem?_eq_getElem hi']
        rw [hev]
        dsimp only
        split
        · rename_i hcond
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          rcases hcond with ⟨⟨hlt, ha_ev⟩, hb_odd⟩
          have hodd_v : (rest[i'].1 * k + rest[i'].2) % 2 = 1 := by
            have : (rest[i'].1 * k) % 2 = 0 := by rw [Nat.mul_mod, ha_ev]; simp
            omega
          have hlt_v : rest[i'].1 * k + rest[i'].2 < 2 ^ c.m * k + c.r :=
            isLtRoot_sound hlt hk
          exact satMask_three_of_ne_D (hmin _ hodd_v hlt_v)
        · exact satMask_seven _
    exact checkRefFast_sound hk hedges' hfits c.proof _ hsat0 htree

def checkCoverFast (m r : Nat) : CoverTree → Bool
  | .open_ => true
  | .excl c => (c.m == m) && (c.r == r) && verifyCertFast c
  | .branch lo hi => checkCoverFast (m + 1) r lo && checkCoverFast (m + 1) (r + 2 ^ m) hi

@[simp] theorem checkCoverFast_open (m r : Nat) :
    checkCoverFast m r .open_ = true := rfl

@[simp] theorem checkCoverFast_branch (m r : Nat) (lo hi : CoverTree) :
    checkCoverFast m r (.branch lo hi) =
      (checkCoverFast (m + 1) r lo && checkCoverFast (m + 1) (r + 2 ^ m) hi) := rfl

theorem coverTreeFast_sound (t : CoverTree) :
    ∀ (m r : Nat), checkCoverFast m r t = true →
      ∀ (M : AlthoferModel) (n : Nat), inCover m r t n = true → ¬ isMinD M n := by
  induction t with
  | open_ =>
    intro m r _ M n hin
    simp [inCover] at hin
  | excl c =>
    intro m r hchk M n hin
    simp only [checkCoverFast, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨hcm, hcr⟩, hvc⟩
    simp only [inCover, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hin
    rcases hin with ⟨hmod, hge⟩
    have hdiv_ge1 : n / 2 ^ m ≥ 1 := by
      have hpos : 2 ^ m > 0 := Nat.pow_pos (by omega)
      have : 2 ^ m ≤ n := by omega
      exact (Nat.le_div_iff_mul_le hpos).mpr (by omega)
    have hn_eq : n = 2 ^ c.m * (n / 2 ^ m) + c.r := by
      rw [hcm, hcr]
      have hdm := Nat.div_add_mod n (2 ^ m)
      omega
    rw [hn_eq]
    exact verifyCertFast_sound c hvc M (n / 2 ^ m) hdiv_ge1
  | branch lo hi ihLo ihHi =>
    intro m r hchk M n hin
    simp only [checkCoverFast, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hlo, hhi⟩
    unfold inCover at hin
    split at hin
    · exact ihLo (m + 1) r hlo M n hin
    · exact ihHi (m + 1) (r + 2 ^ m) hhi M n hin

end AlthoferFast

#print axioms AlthoferFast.getM_setM_eq
#print axioms AlthoferFast.getM_setM_ne
#print axioms AlthoferFast.checkRefFast_sound
#print axioms AlthoferFast.verifyCertFast_sound
#print axioms AlthoferFast.coverTreeFast_sound
