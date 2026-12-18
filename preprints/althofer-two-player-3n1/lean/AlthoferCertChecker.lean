/-
  AlthoferCertChecker.lean — Sound, Pure-Kernel Computable Refutation & Dyadic-Cover Verifier
  for Universal min(D) Exclusions in the Althöfer Two-Player 3n ± 1 Game.

  Zero external dependencies beyond AlthoferGame.lean (pure Lean 4.36.0 Init).
  Zero `sorry`, zero `native_decide`, zero `Classical.choice`, zero custom axioms.
-/

import AlthoferGame

namespace AlthoferCert

open AlthoferGame

-- ============================================================================
-- SECTION 1: Bitmask Encoding of Outcome Domains ({W=1, L=2, D=4})
-- ============================================================================

def hasW (m : Nat) : Bool := (m % 2) == 1
def hasL (m : Nat) : Bool := ((m / 2) % 2) == 1
def hasD (m : Nat) : Bool := ((m / 4) % 2) == 1

def satMask (o : Outcome) (m : Nat) : Prop :=
  match o with
  | .W => hasW m = true
  | .L => hasL m = true
  | .D => hasD m = true

theorem satMask_zero (o : Outcome) : ¬ satMask o 0 := by
  cases o <;> simp [satMask, hasW, hasL, hasD]

theorem satMask_seven (o : Outcome) : satMask o 7 := by
  cases o <;> simp [satMask, hasW, hasL, hasD]

theorem satMask_three_of_ne_D {o : Outcome} (h : o ≠ .D) : satMask o 3 := by
  cases o
  · simp [satMask, hasW]
  · simp [satMask, hasL]
  · exact absurd rfl h

theorem satMask_four_of_D {o : Outcome} (h : o = .D) : satMask o 4 := by
  subst h; simp [satMask, hasD]

theorem satMask_singleton_W : satMask .W 1 := by simp [satMask, hasW]
theorem satMask_singleton_L : satMask .L 2 := by simp [satMask, hasL]
theorem satMask_singleton_D : satMask .D 4 := by simp [satMask, hasD]

private def mk3 (bw bl bd : Bool) : Nat :=
  (if bw then 1 else 0) + (if bl then 2 else 0) + (if bd then 4 else 0)

private theorem mk3_W (bw bl bd : Bool) : hasW (mk3 bw bl bd) = bw := by
  cases bw <;> cases bl <;> cases bd <;> rfl

private theorem mk3_L (bw bl bd : Bool) : hasL (mk3 bw bl bd) = bl := by
  cases bw <;> cases bl <;> cases bd <;> rfl

private theorem mk3_D (bw bl bd : Bool) : hasD (mk3 bw bl bd) = bd := by
  cases bw <;> cases bl <;> cases bd <;> rfl

/-- Exact 1-edge Zermelo arc-consistency propagation on bitmasks (mp, m1, m2). -/
def propTriple (mp m1 m2 : Nat) : Nat × Nat × Nat :=
  let w1 := hasW m1; let l1 := hasL m1; let d1 := hasD m1
  let w2 := hasW m2; let l2 := hasL m2; let d2 := hasD m2
  let wp := hasW mp; let lp := hasL mp; let dp := hasD mp
  let any1 := w1 || l1 || d1
  let any2 := w2 || l2 || d2
  let okW_L1 := wp && l1 && any2
  let okW_L2 := wp && any1 && l2
  let npW := okW_L1 || okW_L2
  let npL := lp && w1 && w2
  let okD_WD := dp && w1 && d2
  let okD_DW := dp && d1 && w2
  let okD_DD := dp && d1 && d2
  let npD := okD_WD || okD_DW || okD_DD
  let n1W := (okW_L2 && w1) || npL || okD_WD
  let n1L := okW_L1 || (okW_L2 && l1)
  let n1D := (okW_L2 && d1) || okD_DW || okD_DD
  let n2W := (okW_L1 && w2) || npL || okD_DW
  let n2L := (okW_L1 && l2) || okW_L2
  let n2D := (okW_L1 && d2) || okD_WD || okD_DD
  (mk3 npW npL npD, mk3 n1W n1L n1D, mk3 n2W n2L n2D)

theorem propTriple_sound {op o1 o2 : Outcome} {mp m1 m2 : Nat}
    (hW : op = .W ↔ o1 = .L ∨ o2 = .L)
    (hL : op = .L ↔ o1 = .W ∧ o2 = .W)
    (hD : op = .D ↔ o1 ≠ .L ∧ o2 ≠ .L ∧ (o1 = .D ∨ o2 = .D))
    (hp : satMask op mp) (h1 : satMask o1 m1) (h2 : satMask o2 m2) :
    satMask op (propTriple mp m1 m2).1 ∧
    satMask o1 (propTriple mp m1 m2).2.1 ∧
    satMask o2 (propTriple mp m1 m2).2.2 := by
  cases op <;> cases o1 <;> cases o2 <;>
    simp only [satMask] at hp h1 h2 ⊢ <;>
    simp_all [propTriple, mk3_W, mk3_L, mk3_D]

-- ============================================================================
-- SECTION 2: List Indexing Helpers (Pure Init, Zero Dependencies)
-- ============================================================================

def getMask (ms : List Nat) (i : Nat) : Nat :=
  match ms[i]? with
  | some x => x
  | none => 7

def setMask (ms : List Nat) (i : Nat) (v : Nat) : List Nat :=
  ms.set i v

theorem getMask_set_eq {ms : List Nat} {i v : Nat} (hi : i < ms.length) :
    getMask (setMask ms i v) i = v := by
  unfold getMask setMask
  simp [List.getElem?_set_self hi]

theorem getMask_set_ne {ms : List Nat} {i j v : Nat} (hne : i ≠ j) :
    getMask (setMask ms i v) j = getMask ms j := by
  unfold getMask setMask
  simp [List.getElem?_set_ne hne]

-- ============================================================================
-- SECTION 3: Symbolic Affine DAG & Edge Soundness
-- ============================================================================

structure EdgeSpec where
  p : Nat
  sIdx : Option Nat
  v2 : Nat
  gIdx : Nat
  deriving Repr

inductive RefTree where
  | step (edgeIdx : Nat) (next : RefTree)
  | contra (nodeIdx : Nat)
  | split (nodeIdx : Nat) (tW tL tD : RefTree)
  deriving Repr

structure MinDCert where
  m : Nat
  r : Nat
  verts : List (Nat × Nat)
  edges : List EdgeSpec
  proof : RefTree
  deriving Repr

def isLtRoot (A0 B0 a b : Nat) : Bool :=
  (a <= A0) && (a + b < A0 + B0)

theorem isLtRoot_sound {A0 B0 a b k : Nat} (h : isLtRoot A0 B0 a b = true) (hk : k ≥ 1) :
    a * k + b < A0 * k + B0 := by
  simp only [isLtRoot, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hle, hlt⟩
  have hkm : a * (k - 1) ≤ A0 * (k - 1) := Nat.mul_le_mul_right (k - 1) hle
  have hk1 : k = (k - 1) + 1 := by omega
  rw [hk1, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one]
  omega

def checkEdge (verts : List (Nat × Nat)) (e : EdgeSpec) : Bool :=
  match verts[e.p]?, verts[e.gIdx]? with
  | some (ap, bp), some (ag, bg) =>
    if (ap % 4 == 0) && (bp % 2 == 1) && (ap + bp >= 3) then
      let gOk :=
        if bp % 4 == 1 then
          (3 * ap == 2 * ag) && (3 * bp - 1 == 2 * bg)
        else
          (3 * ap == 2 * ag) && (3 * bp + 1 == 2 * bg)
      let sOk :=
        match e.sIdx with
        | none => true
        | some si =>
          match verts[si]? with
          | none => false
          | some (as_, bs_) =>
            let pow2 := 2 ^ e.v2
            if bp % 4 == 1 then
              (as_ % 2 == 0) && (bs_ % 2 == 1) && (3 * ap == pow2 * as_) && (3 * bp + 1 == pow2 * bs_)
            else
              (as_ % 2 == 0) && (bs_ % 2 == 1) && (3 * ap == pow2 * as_) && (3 * bp - 1 == pow2 * bs_)
      gOk && sOk
    else
      false
  | _, _ => false

theorem checkEdge_sound {verts : List (Nat × Nat)} {e : EdgeSpec}
    (h : checkEdge verts e = true) (k : Nat) (hk : k ≥ 1) :
    ∃ ap bp ag bg,
      verts[e.p]? = some (ap, bp) ∧
      verts[e.gIdx]? = some (ag, bg) ∧
      (ap * k + bp) % 2 = 1 ∧
      ap * k + bp ≥ 3 ∧
      G_alt (ap * k + bp) = ag * k + bg ∧
      (∀ si, e.sIdx = some si →
        ∃ as_ bs_, verts[si]? = some (as_, bs_) ∧ S_alt (ap * k + bp) = as_ * k + bs_) := by
  unfold checkEdge at h
  cases hp : verts[e.p]? with
  | none => simp [hp] at h
  | some p =>
    cases hg : verts[e.gIdx]? with
    | none => simp [hp, hg] at h
    | some g =>
      rcases p with ⟨ap, bp⟩
      rcases g with ⟨ag, bg⟩
      simp only [hp, hg] at h
      split at h
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨hap4, hbp2⟩, hge3⟩
        have hodd : (ap * k + bp) % 2 = 1 := by
          have hap2 : ap % 2 = 0 := by omega
          have : (ap * k) % 2 = 0 := by rw [Nat.mul_mod, hap2]; simp
          omega
        have hge : ap * k + bp ≥ 3 := by
          have : ap * 1 ≤ ap * k := Nat.mul_le_mul_left ap hk
          omega
        have hmod4 : (ap * k + bp) % 4 = bp % 4 := by
          have : (ap * k) % 4 = 0 := by rw [Nat.mul_mod, hap4]; simp
          omega
        simp only [Bool.and_eq_true] at h
        rcases h with ⟨hgOk, hsOk⟩
        refine ⟨ap, bp, ag, bg, rfl, rfl, hodd, hge, ?_, ?_⟩
        · by_cases hb1 : bp % 4 = 1
          · simp only [hb1, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hgOk
            rcases hgOk with ⟨ha_g, hb_g⟩
            rw [eval_G_1 (by omega)]
            have h1 : 3 * (ap * k) = 2 * (ag * k) := by rw [← Nat.mul_assoc, ha_g, Nat.mul_assoc]
            omega
          · have hne : (bp % 4 == 1) = false := by
              cases hbeq : (bp % 4 == 1)
              · rfl
              · exact absurd (beq_iff_eq.mp hbeq) hb1
            simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hgOk
            rcases hgOk with ⟨ha_g, hb_g⟩
            rw [eval_G_3 (by omega)]
            have h1 : 3 * (ap * k) = 2 * (ag * k) := by rw [← Nat.mul_assoc, ha_g, Nat.mul_assoc]
            omega
        · intro si hsi
          simp only [hsi] at hsOk
          cases hs : verts[si]? with
          | none => simp [hs] at hsOk
          | some sv =>
            rcases sv with ⟨as_, bs_⟩
            simp only [hs] at hsOk
            refine ⟨as_, bs_, rfl, ?_⟩
            by_cases hb1 : bp % 4 = 1
            · simp only [hb1, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hsOk
              rcases hsOk with ⟨⟨⟨has_ev, hbs_odd⟩, ha_s⟩, hb_s⟩
              have hs_odd : (as_ * k + bs_) % 2 = 1 := by
                have : (as_ * k) % 2 = 0 := by rw [Nat.mul_mod, has_ev]; simp
                omega
              have hlin : 3 * (ap * k + bp) + 1 = 2 ^ e.v2 * (as_ * k + bs_) := by
                have h1 : 3 * (ap * k) = 2 ^ e.v2 * (as_ * k) := by
                  rw [← Nat.mul_assoc, ha_s, Nat.mul_assoc]
                rw [Nat.mul_add, Nat.mul_add, h1, ← hb_s]; omega
              exact eval_S_1 (a := e.v2) (by omega) hs_odd hlin
            · have hne : (bp % 4 == 1) = false := by
                cases hbeq : (bp % 4 == 1)
                · rfl
                · exact absurd (beq_iff_eq.mp hbeq) hb1
              simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hsOk
              rcases hsOk with ⟨⟨⟨has_ev, hbs_odd⟩, ha_s⟩, hb_s⟩
              have hs_odd : (as_ * k + bs_) % 2 = 1 := by
                have : (as_ * k) % 2 = 0 := by rw [Nat.mul_mod, has_ev]; simp
                omega
              have hlin : 3 * (ap * k + bp) - 1 = 2 ^ e.v2 * (as_ * k + bs_) := by
                have h1 : 3 * (ap * k) = 2 ^ e.v2 * (as_ * k) := by
                  rw [← Nat.mul_assoc, ha_s, Nat.mul_assoc]
                have h3bp : 3 * bp ≥ 1 := by omega
                rw [Nat.mul_add, Nat.mul_add, h1]
                omega
              exact eval_S_3 (a := e.v2) (by omega) hs_odd hlin
      · simp at h

-- ============================================================================
-- SECTION 4: Refutation Tree Verifier & Soundness Theorem
-- ============================================================================

def applyEdge (e : EdgeSpec) (ms : List Nat) : List Nat :=
  let mp := getMask ms e.p
  let m1 := match e.sIdx with | some si => getMask ms si | none => 7
  let m2 := getMask ms e.gIdx
  let (np, n1, n2) := propTriple mp m1 m2
  let ms1 := setMask ms e.p np
  let ms2 := match e.sIdx with | some si => setMask ms1 si n1 | none => ms1
  setMask ms2 e.gIdx n2

def checkRefTree (edges : List EdgeSpec) (ms : List Nat) : RefTree → Bool
  | .contra u => getMask ms u == 0
  | .step ei next =>
    match edges[ei]? with
    | none => false
    | some e => checkRefTree edges (applyEdge e ms) next
  | .split u tW tL tD =>
    let mu := getMask ms u
    let okW := (!hasW mu) || checkRefTree edges (setMask ms u 1) tW
    let okL := (!hasL mu) || checkRefTree edges (setMask ms u 2) tL
    let okD := (!hasD mu) || checkRefTree edges (setMask ms u 4) tD
    okW && okL && okD

def evalVert (verts : List (Nat × Nat)) (k i : Nat) : Nat :=
  match verts[i]? with
  | some (a, b) => a * k + b
  | none => 1

def AllSat (M : AlthoferModel) (verts : List (Nat × Nat)) (k : Nat) (ms : List Nat) : Prop :=
  ∀ i, i < verts.length → satMask (M.val (evalVert verts k i)) (getMask ms i)

theorem setMask_AllSat {M : AlthoferModel} {verts : List (Nat × Nat)} {k : Nat} {ms : List Nat}
    (hlen : ms.length = verts.length)
    (hsat : AllSat M verts k ms) {u v : Nat}
    (hu : satMask (M.val (evalVert verts k u)) v) :
    AllSat M verts k (setMask ms u v) := by
  intro i hi
  by_cases heq : u = i
  · subst heq
    rw [getMask_set_eq (by omega)]
    exact hu
  · rw [getMask_set_ne heq]
    exact hsat i hi

theorem applyEdge_AllSat {M : AlthoferModel} {verts : List (Nat × Nat)} {k : Nat} (hk : k ≥ 1)
    {ms : List Nat} (hlen : ms.length = verts.length)
    {e : EdgeSpec} (he : checkEdge verts e = true)
    (hsat : AllSat M verts k ms) :
    AllSat M verts k (applyEdge e ms) := by
  rcases checkEdge_sound he k hk with ⟨ap, bp, ag, bg, hp, hg, hodd, hge, hG_eq, hS_eq⟩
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
  have hsat_p : satMask (M.val (ap * k + bp)) (getMask ms e.p) := by
    rw [← hv_p]; exact hsat e.p hp_lt
  have hsat_g : satMask (M.val (G_alt (ap * k + bp))) (getMask ms e.gIdx) := by
    rw [hG_eq, ← hv_g]; exact hsat e.gIdx hg_lt
  have hsat_s : satMask (M.val (S_alt (ap * k + bp)))
      (match e.sIdx with | some si => getMask ms si | none => 7) := by
    cases hsi : e.sIdx with
    | none => exact satMask_seven _
    | some si =>
      rcases hS_eq si hsi with ⟨as_, bs_, hvs, hSeq⟩
      have hsi_lt : si < verts.length := by
        cases hlt : decide (si < verts.length)
        · simp only [decide_eq_false_iff_not] at hlt
          rw [List.getElem?_eq_none (by omega)] at hvs; cases hvs
        · exact decide_eq_true_eq.mp hlt
      have hv_s : evalVert verts k si = as_ * k + bs_ := by simp [evalVert, hvs]
      rw [hSeq, ← hv_s]
      exact hsat si hsi_lt
  have hprop := propTriple_sound
    (M.ax_W (ap * k + bp) hodd hge)
    (M.ax_L (ap * k + bp) hodd hge)
    (M.ax_D (ap * k + bp) hodd hge)
    hsat_p hsat_s hsat_g
  unfold applyEdge
  -- Step through the 3 setMask updates
  have hlen1 : (setMask ms e.p (propTriple (getMask ms e.p)
      (match e.sIdx with | some si => getMask ms si | none => 7) (getMask ms e.gIdx)).1).length = verts.length := by
    simp [setMask, hlen]
  have h1 : AllSat M verts k (setMask ms e.p (propTriple (getMask ms e.p)
      (match e.sIdx with | some si => getMask ms si | none => 7) (getMask ms e.gIdx)).1) := by
    apply setMask_AllSat hlen hsat
    rw [hv_p]; exact hprop.1
  cases hsi : e.sIdx with
  | none =>
    simp only [hsi] at hlen1 h1 hprop ⊢
    apply setMask_AllSat hlen1 h1
    rw [hv_g, ← hG_eq]
    exact hprop.2.2
  | some si =>
    simp only [hsi] at hlen1 h1 hprop ⊢
    rcases hS_eq si hsi with ⟨as_, bs_, hvs, hSeq⟩
    have hv_s : evalVert verts k si = as_ * k + bs_ := by simp [evalVert, hvs]
    have h2 : AllSat M verts k (setMask (setMask ms e.p (propTriple (getMask ms e.p) (getMask ms si) (getMask ms e.gIdx)).1) si
        (propTriple (getMask ms e.p) (getMask ms si) (getMask ms e.gIdx)).2.1) := by
      apply setMask_AllSat hlen1 h1
      rw [hv_s, ← hSeq]
      exact hprop.2.1
    have hlen2 : (setMask (setMask ms e.p (propTriple (getMask ms e.p) (getMask ms si) (getMask ms e.gIdx)).1) si
        (propTriple (getMask ms e.p) (getMask ms si) (getMask ms e.gIdx)).2.1).length = verts.length := by
      simp [setMask, hlen]
    apply setMask_AllSat hlen2 h2
    rw [hv_g, ← hG_eq]
    exact hprop.2.2

theorem applyEdge_length (e : EdgeSpec) (ms : List Nat) : (applyEdge e ms).length = ms.length := by
  unfold applyEdge setMask
  cases e.sIdx <;> simp

theorem checkRefTree_sound {M : AlthoferModel} {verts : List (Nat × Nat)} {edges : List EdgeSpec}
    {k : Nat} (hk : k ≥ 1)
    (hedges : ∀ e ∈ edges, checkEdge verts e = true)
    (t : RefTree) :
    ∀ ms, ms.length = verts.length →
      AllSat M verts k ms →
      checkRefTree edges ms t = true → False := by
  induction t with
  | contra u =>
    intro ms hlen hsat hchk
    simp only [checkRefTree, beq_iff_eq] at hchk
    by_cases hu : u < verts.length
    · have := hsat u hu
      rw [hchk] at this
      exact satMask_zero _ this
    · unfold getMask at hchk
      rw [List.getElem?_eq_none (by omega)] at hchk
      simp at hchk
  | step ei next ih =>
    intro ms hlen hsat hchk
    unfold checkRefTree at hchk
    cases he : edges[ei]? with
    | none => simp [he] at hchk
    | some e =>
      simp only [he] at hchk
      have hmem : e ∈ edges := List.mem_of_getElem? he
      have hsat' := applyEdge_AllSat hk hlen (hedges e hmem) hsat
      have hlen' : (applyEdge e ms).length = verts.length := by rw [applyEdge_length, hlen]
      exact ih (applyEdge e ms) hlen' hsat' hchk
  | split u tW tL tD ihW ihL ihD =>
    intro ms hlen hsat hchk
    simp only [checkRefTree, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hchk
    rcases hchk with ⟨⟨hW, hL⟩, hD⟩
    by_cases hu : u < verts.length
    · have hsu := hsat u hu
      cases hval : M.val (evalVert verts k u)
      · rw [hval] at hsu
        simp only [satMask] at hsu
        rcases hW with hno | hyes
        · rw [hsu] at hno; cases hno
        · have hsat' : AllSat M verts k (setMask ms u 1) :=
            setMask_AllSat hlen hsat (by rw [hval]; exact satMask_singleton_W)
          exact ihW (setMask ms u 1) (by simp [setMask, hlen]) hsat' hyes
      · rw [hval] at hsu
        simp only [satMask] at hsu
        rcases hL with hno | hyes
        · rw [hsu] at hno; cases hno
        · have hsat' : AllSat M verts k (setMask ms u 2) :=
            setMask_AllSat hlen hsat (by rw [hval]; exact satMask_singleton_L)
          exact ihL (setMask ms u 2) (by simp [setMask, hlen]) hsat' hyes
      · rw [hval] at hsu
        simp only [satMask] at hsu
        rcases hD with hno | hyes
        · rw [hsu] at hno; cases hno
        · have hsat' : AllSat M verts k (setMask ms u 4) :=
            setMask_AllSat hlen hsat (by rw [hval]; exact satMask_singleton_D)
          exact ihD (setMask ms u 4) (by simp [setMask, hlen]) hsat' hyes
    · -- If u ≥ verts.length, getMask ms u = 7, so hasW 7 = true and tW must run
      have hm7 : getMask ms u = 7 := by
        unfold getMask; rw [List.getElem?_eq_none (by omega)]
      rw [hm7] at hW
      rcases hW with hno | hyes
      · simp [hasW] at hno
      · have hsat' : AllSat M verts k (setMask ms u 1) := by
          intro i hi
          rw [getMask_set_ne (by omega)]
          exact hsat i hi
        exact ihW (setMask ms u 1) (by simp [setMask, hlen]) hsat' hyes

-- ============================================================================
-- SECTION 5: Top-Level Certificate Verifier & Soundness Theorem
-- ============================================================================

def initMasksAux (A0 B0 : Nat) : Nat → List (Nat × Nat) → List Nat
  | _, [] => []
  | 0, _ :: rest => 4 :: initMasksAux A0 B0 1 rest
  | idx + 1, (a, b) :: rest =>
    (if isLtRoot A0 B0 a b && (a % 2 == 0) && (b % 2 == 1) then 3 else 7) ::
      initMasksAux A0 B0 (idx + 1) rest

theorem initMasksAux_length (A0 B0 idx : Nat) (vs : List (Nat × Nat)) :
    (initMasksAux A0 B0 idx vs).length = vs.length := by
  induction vs generalizing idx with
  | nil => simp [initMasksAux]
  | cons hd tl ih =>
    cases idx <;> simp [initMasksAux, ih]

theorem initMasksAux_get_pos (A0 B0 : Nat) (idx : Nat) (vs : List (Nat × Nat)) (i : Nat)
    (hi : i < vs.length) :
    getMask (initMasksAux A0 B0 (idx + 1) vs) i =
      let v := vs[i]
      if isLtRoot A0 B0 v.1 v.2 && (v.1 % 2 == 0) && (v.2 % 2 == 1) then 3 else 7 := by
  induction vs generalizing idx i with
  | nil => simp at hi
  | cons hd tl ih =>
    cases i with
    | zero =>
      rcases hd with ⟨a, b⟩
      simp [initMasksAux, getMask]
    | succ i' =>
      rcases hd with ⟨a, b⟩
      simp only [initMasksAux, getMask, List.getElem?_cons_succ, List.getElem_cons_succ]
      exact ih idx i' (by simp at hi; omega)

def verifyCert (c : MinDCert) : Bool :=
  let A0 := 2 ^ c.m
  let rootOk :=
    match c.verts with
    | (a0, b0) :: _ => (a0 == A0) && (b0 == c.r)
    | [] => false
  let edgesOk := c.edges.all (checkEdge c.verts)
  let ms0 := initMasksAux A0 c.r 0 c.verts
  rootOk && edgesOk && checkRefTree c.edges ms0 c.proof

/-- Master Certificate Soundness Theorem (Pure Kernel, Zero `sorry`, Zero `Classical.choice`!):
    If `verifyCert c = true`, then for EVERY valid Althöfer model `M` and EVERY `k ≥ 1`,
    `2 ^ c.m * k + c.r` CANNOT be `min(D)`. -/
theorem verifyCert_sound (c : MinDCert) (h : verifyCert c = true) :
    ∀ (M : AlthoferModel) (k : Nat), k ≥ 1 → ¬ isMinD M (2 ^ c.m * k + c.r) := by
  intro M k hk ⟨hD, hmin⟩
  unfold verifyCert at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hroot, hedges⟩, htree⟩
  cases hvs : c.verts with
  | nil => simp [hvs] at hroot
  | cons v0 rest =>
    rcases v0 with ⟨a0, b0⟩
    simp only [hvs, Bool.and_eq_true, beq_iff_eq] at hroot
    rcases hroot with ⟨ha0, hb0⟩
    subst ha0; subst hb0
    have hedges' : ∀ e ∈ c.edges, checkEdge c.verts e = true := by
      intro e he
      exact (List.all_eq_true.mp hedges) e he
    have hsat0 : AllSat M c.verts k (initMasksAux (2 ^ c.m) c.r 0 c.verts) := by
      intro i hi
      cases i with
      | zero =>
        simp only [hvs, initMasksAux, getMask, evalVert, List.getElem?_cons_zero]
        exact satMask_four_of_D hD
      | succ i' =>
        simp only [hvs, initMasksAux, getMask, List.getElem?_cons_succ]
        have hi' : i' < rest.length := by simp [hvs] at hi; omega
        have hget := initMasksAux_get_pos (2 ^ c.m) c.r 0 rest i' hi'
        simp only [getMask] at hget
        rw [hget]
        have hev : evalVert ((2 ^ c.m, c.r) :: rest) k (i' + 1) = rest[i'].1 * k + rest[i'].2 := by
          simp [evalVert, List.getElem?_eq_getElem hi']
        rw [hev]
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
    have hlen0 : (initMasksAux (2 ^ c.m) c.r 0 c.verts).length = c.verts.length :=
      initMasksAux_length _ _ _ _
    exact checkRefTree_sound hk hedges' c.proof _ hlen0 hsat0 htree

-- ============================================================================
-- SECTION 6: Dyadic CoverTree (Structural Disjointness & Exact Density Theorem!)
-- ============================================================================

/-- Binary dyadic trie partitioning odd residue classes mod 2^m:
    `excl c` certifies the entire residue class 2^m*k + r (k ≥ 1) cannot be min(D);
    `open_` leaves the residue class uncertified (open);
    `branch lo hi` partitions 2^m*k + r into 2^(m+1)*k + r and 2^(m+1)*k + (r + 2^m). -/
inductive CoverTree where
  | excl (c : MinDCert)
  | open_
  | branch (lo hi : CoverTree)
  deriving Repr

/-- Verify every leaf certificate matches its structural dyadic position (m, r) and passes verifyCert. -/
def checkCover (m r : Nat) : CoverTree → Bool
  | .open_ => true
  | .excl c => (c.m == m) && (c.r == r) && verifyCert c
  | .branch lo hi => checkCover (m + 1) r lo && checkCover (m + 1) (r + 2 ^ m) hi

/-- Membership test for an integer n in the excluded set of a CoverTree rooted at (m, r). -/
def inCover (m r : Nat) : CoverTree → Nat → Bool
  | .open_, _ => false
  | .excl _, n => (n % 2 ^ m == r) && (n >= 2 ^ m + r)
  | .branch lo hi, n =>
    if (n / 2 ^ m) % 2 == 0 then inCover (m + 1) r lo n
    else inCover (m + 1) (r + 2 ^ m) hi n

/-- Exact count of odd residue classes mod 2^M_max excluded by this CoverTree
    (out of 2^(M_max - 1) total odd classes; disjointness is structural!). -/
def coverCount (M_max m : Nat) : CoverTree → Nat
  | .open_ => 0
  | .excl _ => 2 ^ (M_max - m)
  | .branch lo hi => coverCount M_max (m + 1) lo + coverCount M_max (m + 1) hi

/-- Check max depth of CoverTree ≤ M_max (with strict `m < M_max` on `branch`)
    so every leaf weight `2 ^ (M_max - m)` is exact. -/
def checkDepth (M_max m : Nat) : CoverTree → Bool
  | .open_ => true
  | .excl _ => m <= M_max
  | .branch lo hi => (m < M_max) && checkDepth M_max (m + 1) lo && checkDepth M_max (m + 1) hi

/-- Master CoverTree Soundness Theorem:
    Every integer n accepted by a verified CoverTree CANNOT be min(D) in ANY Althöfer model! -/
theorem coverTree_sound (t : CoverTree) :
    ∀ (m r : Nat), checkCover m r t = true →
      ∀ (M : AlthoferModel) (n : Nat), inCover m r t n = true → ¬ isMinD M n := by
  induction t with
  | open_ =>
    intro m r _ M n hin
    simp [inCover] at hin
  | excl c =>
    intro m r hchk M n hin
    simp only [checkCover, Bool.and_eq_true, beq_iff_eq] at hchk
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
    exact verifyCert_sound c hvc M (n / 2 ^ m) hdiv_ge1
  | branch lo hi ihLo ihHi =>
    intro m r hchk M n hin
    simp only [checkCover, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hlo, hhi⟩
    unfold inCover at hin
    split at hin
    · exact ihLo (m + 1) r hlo M n hin
    · exact ihHi (m + 1) (r + 2 ^ m) hhi M n hin

/-- Residue-class membership modulo 2^M_max (drops the lower-bound guard for clean counting). -/
def inCoverMod (m r : Nat) : CoverTree → Nat → Bool
  | .open_, _ => false
  | .excl _, x => x % 2 ^ m == r
  | .branch lo hi, x =>
    if (x / 2 ^ m) % 2 == 0 then inCoverMod (m + 1) r lo x
    else inCoverMod (m + 1) (r + 2 ^ m) hi x

theorem inCover_of_inCoverMod (t : CoverTree) :
    ∀ (M_max m r : Nat), checkDepth M_max m t = true → r < 2 ^ m →
      ∀ (n : Nat), n ≥ 2 ^ (M_max + 1) → inCoverMod m r t n = true → inCover m r t n = true := by
  induction t with
  | open_ => intro _ _ _ _ _ _ _ h; simp [inCoverMod] at h
  | excl c =>
    intro M_max m r hd hr n hn hm
    simp only [checkDepth, decide_eq_true_eq] at hd
    simp only [inCoverMod, beq_iff_eq] at hm
    simp only [inCover, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    refine ⟨hm, ?_⟩
    have hpow : 2 ^ m ≤ 2 ^ M_max := Nat.pow_le_pow_right (by omega) hd
    have hpow2 : 2 ^ (M_max + 1) = 2 * 2 ^ M_max := by rw [Nat.pow_succ]; omega
    omega
  | branch lo hi ihLo ihHi =>
    intro M_max m r hd hr n hn hm
    simp only [checkDepth, Bool.and_eq_true, decide_eq_true_eq] at hd
    rcases hd with ⟨⟨_, hd1⟩, hd2⟩
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    unfold inCoverMod at hm
    unfold inCover
    split at hm
    · rename_i h0
      simp only [h0, ↓reduceIte]
      exact ihLo M_max (m + 1) r hd1 (by omega) n hn hm
    · rename_i h0
      simp only [h0]
      exact ihHi M_max (m + 1) (r + 2 ^ m) hd2 (by omega) n hn hm

/-- Helper: splitting `countP p (List.range (2 * N))` into even (`2 * q`) and odd (`2 * q + 1`) indices. -/
private theorem countP_range_two_mul (p : Nat → Bool) (N : Nat) :
    (List.range (2 * N)).countP p =
      (List.range N).countP (fun q => p (2 * q)) +
      (List.range N).countP (fun q => p (2 * q + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : 2 * (N + 1) = 2 * N + 1 + 1 := by omega
    rw [h1, List.range_succ, List.range_succ, List.countP_append, List.countP_append]
    rw [List.range_succ, List.countP_append, List.countP_append]
    simp only [List.countP_cons, List.countP_nil]
    omega

/-- Exact Counting Theorem: for any verified CoverTree of depth ≤ M_max, the exact number of
    integers `x = q * 2^m + r` (`0 ≤ q < 2^(M_max - m)`) accepted by `inCoverMod m r t`
    is EXACTLY `coverCount M_max m t`! At root `(m = 1, r = 1)`, this counts the exact number
    of odd residue classes mod `2 ^ M_max` (out of `2 ^ (M_max - 1)`) proven unable to be min(D)! -/
def countInRange (M_max m r : Nat) (t : CoverTree) : Nat :=
  (List.range (2 ^ (M_max - m))).countP (fun q => inCoverMod m r t (q * 2 ^ m + r))

theorem countInRange_eq_coverCount (t : CoverTree) :
    ∀ (M_max m r : Nat), checkDepth M_max m t = true → r < 2 ^ m →
      countInRange M_max m r t = coverCount M_max m t := by
  induction t with
  | open_ =>
    intro M_max m r _ _
    unfold countInRange coverCount inCoverMod
    simp
  | excl c =>
    intro M_max m r _ hr
    unfold countInRange coverCount inCoverMod
    have hall : ∀ q ∈ List.range (2 ^ (M_max - m)), ((q * 2 ^ m + r) % 2 ^ m == r) = true := by
      intro q _
      simp only [beq_iff_eq]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    rw [List.countP_eq_length.mpr hall, List.length_range]
  | branch lo hi ihLo ihHi =>
    intro M_max m r hd hr
    simp only [checkDepth, Bool.and_eq_true, decide_eq_true_eq] at hd
    rcases hd with ⟨⟨hm_lt, hd1⟩, hd2⟩
    have hpow_diff : 2 ^ (M_max - m) = 2 * 2 ^ (M_max - (m + 1)) := by
      have hexp : M_max - m = (M_max - (m + 1)) + 1 := by omega
      rw [hexp, Nat.pow_succ]; omega
    have hpow_m : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
    have hpos : 2 ^ m > 0 := Nat.pow_pos (by omega)
    unfold countInRange coverCount
    rw [hpow_diff, countP_range_two_mul]
    have hEven : ∀ q, inCoverMod m r (.branch lo hi) (2 * q * 2 ^ m + r) =
        inCoverMod (m + 1) r lo (q * 2 ^ (m + 1) + r) := by
      intro q
      conv => lhs; unfold inCoverMod
      have hdiv : (2 * q * 2 ^ m + r) / 2 ^ m = 2 * q := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hr]; omega
      have hmod2 : ((2 * q * 2 ^ m + r) / 2 ^ m) % 2 = 0 := by rw [hdiv]; omega
      simp only [hmod2, beq_self_eq_true, ↓reduceIte]
      have heq : 2 * q * 2 ^ m + r = q * 2 ^ (m + 1) + r := by
        rw [hpow_m, Nat.mul_left_comm, Nat.mul_assoc]
      rw [heq]
    have hOdd : ∀ q, inCoverMod m r (.branch lo hi) ((2 * q + 1) * 2 ^ m + r) =
        inCoverMod (m + 1) (r + 2 ^ m) hi (q * 2 ^ (m + 1) + (r + 2 ^ m)) := by
      intro q
      conv => lhs; unfold inCoverMod
      have hdiv : ((2 * q + 1) * 2 ^ m + r) / 2 ^ m = 2 * q + 1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hr]; omega
      have hmod2 : (((2 * q + 1) * 2 ^ m + r) / 2 ^ m) % 2 = 1 := by rw [hdiv]; omega
      have hne : ((((2 * q + 1) * 2 ^ m + r) / 2 ^ m) % 2 == 0) = false := by
        rw [hmod2]; rfl
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have heq : (2 * q + 1) * 2 ^ m + r = q * 2 ^ (m + 1) + (r + 2 ^ m) := by
        rw [Nat.add_mul, Nat.one_mul, hpow_m, Nat.mul_left_comm, Nat.mul_assoc]; omega
      rw [heq]
    simp only [hEven, hOdd]
    have h1 := ihLo M_max (m + 1) r hd1 (by omega)
    have h2 := ihHi M_max (m + 1) (r + 2 ^ m) hd2 (by omega)
    unfold countInRange at h1 h2
    rw [h1, h2]

-- ============================================================================
-- SECTION 7: Unconditional Pure-DW Forced-Descent Checker (x ∈ D ⇒ S(x) ∈ D!)
-- Zero < n_0 hypothesis! Applies to EVERY draw x ∈ D, not just min(D)!
-- ============================================================================

def initPureDWMasks : Nat → List (Nat × Nat) → List Nat
  | _, [] => []
  | 0, _ :: rest => 4 :: initPureDWMasks 1 rest
  | 1, _ :: rest => 1 :: initPureDWMasks 2 rest
  | idx + 2, _ :: rest => 7 :: initPureDWMasks (idx + 2) rest

theorem initPureDWMasks_length (idx : Nat) (vs : List (Nat × Nat)) :
    (initPureDWMasks idx vs).length = vs.length := by
  induction vs generalizing idx with
  | nil => simp [initPureDWMasks]
  | cons _ tl ih =>
    match idx with
    | 0 => simp [initPureDWMasks, ih]
    | 1 => simp [initPureDWMasks, ih]
    | n + 2 => simp [initPureDWMasks, ih]

theorem initPureDWMasks_get_ge2 (idx : Nat) (vs : List (Nat × Nat)) (i : Nat) (hi : i < vs.length) :
    getMask (initPureDWMasks (idx + 2) vs) i = 7 := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons _ tl ih =>
    cases i with
    | zero => simp [initPureDWMasks, getMask]
    | succ i' =>
      simp only [initPureDWMasks, getMask, List.getElem?_cons_succ]
      exact ih i' (by simp at hi; omega)

/-- Verify a Pure-DW forced-descent certificate:
    verts[0] = (2^m, r), edges[0] connects p=0 to sIdx = some 1 (proving verts[1] = S_alt(verts[0])),
    and RefTree derives False from ONLY (verts[0] = D ∧ verts[1] = W) with ZERO < n_0 assumptions! -/
def verifyPureDWCert (c : MinDCert) : Bool :=
  let A0 := 2 ^ c.m
  let rootOk :=
    match c.verts with
    | (a0, b0) :: _ :: _ => (a0 == A0) && (b0 == c.r)
    | _ => false
  let firstEdgeOk :=
    match c.edges with
    | e0 :: _ => (e0.p == 0) && (e0.sIdx == some 1)
    | [] => false
  let edgesOk := c.edges.all (checkEdge c.verts)
  let ms0 := initPureDWMasks 0 c.verts
  rootOk && firstEdgeOk && edgesOk && checkRefTree c.edges ms0 c.proof

/-- Master Pure-DW Soundness Theorem (NO min(D) assumption!):
    If `verifyPureDWCert c = true`, then for EVERY Althöfer model `M` and EVERY `k ≥ 1`,
    `M.val (2^c.m * k + c.r) = .D → M.val (S_alt (2^c.m * k + c.r)) = .D`! -/
theorem verifyPureDWCert_sound (c : MinDCert) (h : verifyPureDWCert c = true) :
    ∀ (M : AlthoferModel) (k : Nat), k ≥ 1 →
      M.val (2 ^ c.m * k + c.r) = .D → M.val (S_alt (2 ^ c.m * k + c.r)) = .D := by
  intro M k hk hD
  unfold verifyPureDWCert at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hroot, hfe⟩, hedges⟩, htree⟩
  cases hvs : c.verts with
  | nil => simp [hvs] at hroot
  | cons v0 rest1 =>
    cases rest1 with
    | nil => simp [hvs] at hroot
    | cons v1 rest2 =>
      rcases v0 with ⟨a0, b0⟩
      simp only [hvs, Bool.and_eq_true, beq_iff_eq] at hroot
      rcases hroot with ⟨ha0, hb0⟩
      subst ha0; subst hb0
      cases hes : c.edges with
      | nil => simp [hes] at hfe
      | cons e0 es =>
        simp only [hes, Bool.and_eq_true, beq_iff_eq] at hfe
        rcases hfe with ⟨he0p, he0s⟩
        have hedges' : ∀ e ∈ c.edges, checkEdge c.verts e = true := by
          intro e he; exact (List.all_eq_true.mp hedges) e he
        have he0_chk : checkEdge c.verts e0 = true := hedges' e0 (by rw [hes]; simp)
        rcases checkEdge_sound he0_chk k hk with ⟨ap, bp, _, _, hp, _, hodd0, hge0, _, hS0⟩
        rw [he0p, hvs] at hp
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hp
        rcases hp with ⟨hap, hbp⟩
        subst hap; subst hbp
        rcases hS0 1 he0s with ⟨as1, bs1, hv1, hS_eq⟩
        rw [hvs] at hv1
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hv1
        have hS_ne_L : M.val (S_alt (2 ^ c.m * k + c.r)) ≠ .L :=
          ((M.ax_D (2 ^ c.m * k + c.r) hodd0 hge0).1 hD).1
        -- Case split on M.val (S_alt n): L is impossible; D is what we want; W contradicts RefTree!
        cases hSval : M.val (S_alt (2 ^ c.m * k + c.r))
        · exfalso
          have hsat0 : AllSat M c.verts k (initPureDWMasks 0 c.verts) := by
            intro i hi
            cases i with
            | zero =>
              simp only [hvs, initPureDWMasks, getMask, evalVert, List.getElem?_cons_zero]
              exact satMask_four_of_D hD
            | succ i1 =>
              cases i1 with
              | zero =>
                simp only [hvs, initPureDWMasks, getMask, evalVert, List.getElem?_cons_succ, List.getElem?_cons_zero]
                rw [hv1, ← hS_eq, hSval]
                exact satMask_singleton_W
              | succ i2 =>
                simp only [hvs, initPureDWMasks, getMask, List.getElem?_cons_succ]
                have hi2 : i2 < rest2.length := by simp [hvs] at hi; omega
                have hget := initPureDWMasks_get_ge2 0 rest2 i2 hi2
                simp only [getMask] at hget
                rw [hget]
                exact satMask_seven _
          have hlen0 : (initPureDWMasks 0 c.verts).length = c.verts.length :=
            initPureDWMasks_length 0 c.verts
          exact checkRefTree_sound hk hedges' c.proof _ hlen0 hsat0 htree
        · exact absurd hSval hS_ne_L
        · rfl

/-- Dyadic CoverTree checker for Pure-DW global forced descent (x ∈ D ⇒ S(x) ∈ D). -/
def checkPureDWCover (m r : Nat) : CoverTree → Bool
  | .open_ => true
  | .excl c => (c.m == m) && (c.r == r) && verifyPureDWCert c
  | .branch lo hi => checkPureDWCover (m + 1) r lo && checkPureDWCover (m + 1) (r + 2 ^ m) hi

/-- Master Pure-DW CoverTree Soundness Theorem (NO min(D) hypothesis!):
    Every integer n accepted by a verified Pure-DW CoverTree obeys `M.val n = .D → M.val (S_alt n) = .D`! -/
theorem pureDWCoverTree_sound (t : CoverTree) :
    ∀ (m r : Nat), checkPureDWCover m r t = true →
      ∀ (M : AlthoferModel) (n : Nat), inCover m r t n = true →
        M.val n = .D → M.val (S_alt n) = .D := by
  induction t with
  | open_ => intro _ _ _ _ _ hin; simp [inCover] at hin
  | excl c =>
    intro m r hchk M n hin hD
    simp only [checkPureDWCover, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨hcm, hcr⟩, hvc⟩
    simp only [inCover, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hin
    rcases hin with ⟨hmod, hge⟩
    have hdiv_ge1 : n / 2 ^ m ≥ 1 := by
      have hpos : 2 ^ m > 0 := Nat.pow_pos (by omega)
      have : 2 ^ m ≤ n := by omega
      exact (Nat.le_div_iff_mul_le hpos).mpr (by omega)
    have hn_eq : n = 2 ^ c.m * (n / 2 ^ m) + c.r := by
      rw [hcm, hcr]; have hdm := Nat.div_add_mod n (2 ^ m); omega
    rw [hn_eq] at hD ⊢
    exact verifyPureDWCert_sound c hvc M (n / 2 ^ m) hdiv_ge1 hD
  | branch lo hi ihLo ihHi =>
    intro m r hchk M n hin hD
    simp only [checkPureDWCover, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hlo, hhi⟩
    unfold inCover at hin
    split at hin
    · exact ihLo (m + 1) r hlo M n hin hD
    · exact ihHi (m + 1) (r + 2 ^ m) hhi M n hin hD

end AlthoferCert

#print axioms AlthoferCert.propTriple_sound
#print axioms AlthoferCert.checkEdge_sound
#print axioms AlthoferCert.checkRefTree_sound
#print axioms AlthoferCert.verifyCert_sound
#print axioms AlthoferCert.coverTree_sound
#print axioms AlthoferCert.inCover_of_inCoverMod
#print axioms AlthoferCert.countInRange_eq_coverCount
#print axioms AlthoferCert.verifyPureDWCert_sound
#print axioms AlthoferCert.pureDWCoverTree_sound

