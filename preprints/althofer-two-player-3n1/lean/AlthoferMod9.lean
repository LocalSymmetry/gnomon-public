/-
  AlthoferMod9.lean — Exact (2, 3)-Adic Bit-Packed Verifier & Counting Theorem
  for Progressions `9 * 2^m * k + r` (unlocking 2-step backward G^{-2}(n) < n_0!).

  Pure Lean 4.36.0 Init (depends only on AlthoferBackward.lean).
  Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

import AlthoferBackward

namespace AlthoferMod9

open AlthoferGame AlthoferCert AlthoferFast AlthoferBackward

-- ============================================================================
-- SECTION 1: Bit-Packed Verifier & Soundness for `9 * 2^m * k + r`
-- ============================================================================

def verifyCertFast9 (c : MinDCert) : Bool :=
  let A0 := 9 * 2 ^ c.m
  let rootOk :=
    match c.verts with
    | (a0, b0) :: _ => (a0 == A0) && (b0 == c.r)
    | [] => false
  let edgesOk := c.edges.all (fun e => edgeFits e && checkEdge c.verts e)
  let ms0 := packMasks (initMasksAux A0 c.r 0 c.verts)
  rootOk && edgesOk && checkRefFast c.verts.length c.edges.length (packEdges c.edges) ms0 c.proof

theorem verifyCertFast9_sound (c : MinDCert) (h : verifyCertFast9 c = true) :
    ∀ (M : AlthoferModel) (k : Nat), k ≥ 1 → ¬ isMinD M (9 * 2 ^ c.m * k + c.r) := by
  intro M k hk ⟨hD, hmin⟩
  unfold verifyCertFast9 at h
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
    have hlen0 : (initMasksAux (9 * 2 ^ c.m) c.r 0 c.verts).length = c.verts.length :=
      initMasksAux_length _ _ _ _
    have hsat0 : AllSatN M c.verts k (packMasks (initMasksAux (9 * 2 ^ c.m) c.r 0 c.verts)) := by
      intro i hi
      have hi_m : i < (initMasksAux (9 * 2 ^ c.m) c.r 0 c.verts).length := by omega
      rw [getM_packMasks _ i hi_m]
      cases i with
      | zero =>
        simp only [hvs, initMasksAux, evalVert, List.getElem_cons_zero, List.getElem?_cons_zero]
        exact satMask_four_of_D hD
      | succ i' =>
        have hi' : i' < rest.length := by simp [hvs] at hi; omega
        have hget := initMasksAux_get_pos (9 * 2 ^ c.m) c.r 0 rest i' hi'
        have hidx : (initMasksAux (9 * 2 ^ c.m) c.r 0 c.verts)[i' + 1] =
            (initMasksAux (9 * 2 ^ c.m) c.r 1 rest)[i']'(by rw [initMasksAux_length]; exact hi') := by
          simp [hvs, initMasksAux]
        have hget2 : getMask (initMasksAux (9 * 2 ^ c.m) c.r 1 rest) i' =
            (initMasksAux (9 * 2 ^ c.m) c.r 1 rest)[i']'(by rw [initMasksAux_length]; exact hi') := by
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
          have hlt_v : rest[i'].1 * k + rest[i'].2 < 9 * 2 ^ c.m * k + c.r :=
            isLtRoot_sound hlt hk
          exact satMask_three_of_ne_D (hmin _ hodd_v hlt_v)
        · exact satMask_seven _
    exact checkRefFast_sound hk hedges' hfits c.proof _ hsat0 htree

-- ============================================================================
-- SECTION 2: Dyadic CoverTree Checker & Exact Density Counting mod `9 * 2^M`
-- ============================================================================

def checkCover9 (m r : Nat) : CoverTree → Bool
  | .open_ => true
  | .excl c => (c.m == m) && (c.r == r) && verifyCertFast9 c
  | .branch lo hi => checkCover9 (m + 1) r lo && checkCover9 (m + 1) (r + 9 * 2 ^ m) hi

@[simp] theorem checkCover9_open (m r : Nat) : checkCover9 m r .open_ = true := rfl

@[simp] theorem checkCover9_branch (m r : Nat) (lo hi : CoverTree) :
    checkCover9 m r (.branch lo hi) =
      (checkCover9 (m + 1) r lo && checkCover9 (m + 1) (r + 9 * 2 ^ m) hi) := rfl

def inCover9 (m r : Nat) : CoverTree → Nat → Bool
  | .open_, _ => false
  | .excl _, n => (n % (9 * 2 ^ m) == r) && (n >= 9 * 2 ^ m + r)
  | .branch lo hi, n =>
    if (n / (9 * 2 ^ m)) % 2 == 0 then inCover9 (m + 1) r lo n
    else inCover9 (m + 1) (r + 9 * 2 ^ m) hi n

theorem coverTree9_sound (t : CoverTree) :
    ∀ (m r : Nat), checkCover9 m r t = true →
      ∀ (M : AlthoferModel) (n : Nat), inCover9 m r t n = true → ¬ isMinD M n := by
  induction t with
  | open_ => intro m r _ M n hin; simp [inCover9] at hin
  | excl c =>
    intro m r hchk M n hin
    simp only [checkCover9, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨hcm, hcr⟩, hvc⟩
    simp only [inCover9, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hin
    rcases hin with ⟨hmod, hge⟩
    have hpos : 9 * 2 ^ m > 0 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    have hdiv_ge1 : n / (9 * 2 ^ m) ≥ 1 := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
    have hn_eq : n = 9 * 2 ^ c.m * (n / (9 * 2 ^ m)) + c.r := by
      rw [hcm, hcr]
      have hdm := Nat.div_add_mod n (9 * 2 ^ m)
      omega
    rw [hn_eq]
    exact verifyCertFast9_sound c hvc M (n / (9 * 2 ^ m)) hdiv_ge1
  | branch lo hi ihLo ihHi =>
    intro m r hchk M n hin
    simp only [checkCover9, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hlo, hhi⟩
    unfold inCover9 at hin
    split at hin
    · exact ihLo (m + 1) r hlo M n hin
    · exact ihHi (m + 1) (r + 9 * 2 ^ m) hhi M n hin

def inCoverMod9 (m r : Nat) : CoverTree → Nat → Bool
  | .open_, _ => false
  | .excl _, x => x % (9 * 2 ^ m) == r
  | .branch lo hi, x =>
    if (x / (9 * 2 ^ m)) % 2 == 0 then inCoverMod9 (m + 1) r lo x
    else inCoverMod9 (m + 1) (r + 9 * 2 ^ m) hi x

theorem inCover9_of_inCoverMod9 (t : CoverTree) :
    ∀ (M_max m r : Nat), checkDepth M_max m t = true → r < 9 * 2 ^ m →
      ∀ (n : Nat), n ≥ 9 * 2 ^ (M_max + 1) → inCoverMod9 m r t n = true → inCover9 m r t n = true := by
  induction t with
  | open_ => intro _ _ _ _ _ _ _ h; simp [inCoverMod9] at h
  | excl c =>
    intro M_max m r hd hr n hn hm
    simp only [checkDepth, decide_eq_true_eq] at hd
    simp only [inCoverMod9, beq_iff_eq] at hm
    simp only [inCover9, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    refine ⟨hm, ?_⟩
    have hpow : 2 ^ m ≤ 2 ^ M_max := Nat.pow_le_pow_right (by omega) hd
    have hpow2 : 2 ^ (M_max + 1) = 2 * 2 ^ M_max := by rw [Nat.pow_succ]; omega
    omega
  | branch lo hi ihLo ihHi =>
    intro M_max m r hd hr n hn hm
    simp only [checkDepth, Bool.and_eq_true, decide_eq_true_eq] at hd
    rcases hd with ⟨⟨_, hd1⟩, hd2⟩
    have hpow : 9 * 2 ^ (m + 1) = 9 * 2 ^ m + 9 * 2 ^ m := by rw [Nat.pow_succ]; omega
    unfold inCoverMod9 at hm
    unfold inCover9
    split at hm
    · rename_i h0
      simp only [h0, ↓reduceIte]
      exact ihLo M_max (m + 1) r hd1 (by omega) n hn hm
    · rename_i h0
      simp only [h0]
      exact ihHi M_max (m + 1) (r + 9 * 2 ^ m) hd2 (by omega) n hn hm

private theorem countP_range_two_mul9 (p : Nat → Bool) (N : Nat) :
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

def countInRange9 (M_max m r : Nat) (t : CoverTree) : Nat :=
  (List.range (2 ^ (M_max - m))).countP (fun q => inCoverMod9 m r t (q * (9 * 2 ^ m) + r))

theorem countInRange9_eq_coverCount (t : CoverTree) :
    ∀ (M_max m r : Nat), checkDepth M_max m t = true → r < 9 * 2 ^ m →
      countInRange9 M_max m r t = coverCount M_max m t := by
  induction t with
  | open_ => intro M_max m r _ _; unfold countInRange9 coverCount inCoverMod9; simp
  | excl c =>
    intro M_max m r _ hr
    unfold countInRange9 coverCount inCoverMod9
    have hall : ∀ q ∈ List.range (2 ^ (M_max - m)), ((q * (9 * 2 ^ m) + r) % (9 * 2 ^ m) == r) = true := by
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
    have hpow_m : 9 * 2 ^ (m + 1) = 2 * (9 * 2 ^ m) := by rw [Nat.pow_succ]; omega
    have hpos : 9 * 2 ^ m > 0 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    unfold countInRange9 coverCount
    rw [hpow_diff, countP_range_two_mul9]
    have hEven : ∀ q, inCoverMod9 m r (.branch lo hi) (2 * q * (9 * 2 ^ m) + r) =
        inCoverMod9 (m + 1) r lo (q * (9 * 2 ^ (m + 1)) + r) := by
      intro q
      conv => lhs; unfold inCoverMod9
      have hdiv : (2 * q * (9 * 2 ^ m) + r) / (9 * 2 ^ m) = 2 * q := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hr]; omega
      have hmod2 : ((2 * q * (9 * 2 ^ m) + r) / (9 * 2 ^ m)) % 2 = 0 := by rw [hdiv]; omega
      simp only [hmod2, beq_self_eq_true, ↓reduceIte]
      have heq : 2 * q * (9 * 2 ^ m) + r = q * (9 * 2 ^ (m + 1)) + r := by
        rw [hpow_m, Nat.mul_comm 2 q, Nat.mul_assoc]
      rw [heq]
    have hOdd : ∀ q, inCoverMod9 m r (.branch lo hi) ((2 * q + 1) * (9 * 2 ^ m) + r) =
        inCoverMod9 (m + 1) (r + 9 * 2 ^ m) hi (q * (9 * 2 ^ (m + 1)) + (r + 9 * 2 ^ m)) := by
      intro q
      conv => lhs; unfold inCoverMod9
      have hdiv : ((2 * q + 1) * (9 * 2 ^ m) + r) / (9 * 2 ^ m) = 2 * q + 1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hr]; omega
      have hmod2 : (((2 * q + 1) * (9 * 2 ^ m) + r) / (9 * 2 ^ m)) % 2 = 1 := by rw [hdiv]; omega
      have hne : ((((2 * q + 1) * (9 * 2 ^ m) + r) / (9 * 2 ^ m)) % 2 == 0) = false := by
        rw [hmod2]; rfl
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have heq : (2 * q + 1) * (9 * 2 ^ m) + r = q * (9 * 2 ^ (m + 1)) + (r + 9 * 2 ^ m) := by
        rw [Nat.add_mul, Nat.one_mul, hpow_m, Nat.mul_comm 2 q, Nat.mul_assoc]; omega
      rw [heq]
    simp only [hEven, hOdd]
    have h1 := ihLo M_max (m + 1) r hd1 (by omega)
    have h2 := ihHi M_max (m + 1) (r + 9 * 2 ^ m) hd2 (by omega)
    unfold countInRange9 at h1 h2
    rw [h1, h2]

-- ============================================================================
-- SECTION 3: 9-Way Mod-18 Partition of ALL Odd Natural Numbers
-- ============================================================================

def inCoverMod18 (t1 t3 t5 t7 t9 t11 t13 t15 t17 : CoverTree) (n : Nat) : Bool :=
  match n % 18 with
  | 1  => inCoverMod9 1 1 t1 n
  | 3  => inCoverMod9 1 3 t3 n
  | 5  => inCoverMod9 1 5 t5 n
  | 7  => inCoverMod9 1 7 t7 n
  | 9  => inCoverMod9 1 9 t9 n
  | 11 => inCoverMod9 1 11 t11 n
  | 13 => inCoverMod9 1 13 t13 n
  | 15 => inCoverMod9 1 15 t15 n
  | 17 => inCoverMod9 1 17 t17 n
  | _  => false

/-- Exact count of ALL odd residue classes mod `9 * 2^M_max` (out of `9 * 2^(M_max - 1)`)
    excluded by `(t1, t3, t5, t7, t9, t11, t13, t15, t17)`. -/
def countOddMod18 (M_max : Nat) (t1 t3 t5 t7 t9 t11 t13 t15 t17 : CoverTree) : Nat :=
  (List.range (9 * 2 ^ (M_max - 1))).countP
    (fun q => inCoverMod18 t1 t3 t5 t7 t9 t11 t13 t15 t17 (2 * q + 1))

private theorem countP_range_three_mul9 (p : Nat → Bool) (N : Nat) :
    (List.range (3 * N)).countP p =
      (List.range N).countP (fun q => p (3 * q)) +
      (List.range N).countP (fun q => p (3 * q + 1)) +
      (List.range N).countP (fun q => p (3 * q + 2)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : 3 * (N + 1) = 3 * N + 1 + 1 + 1 := by omega
    rw [h1, List.range_succ, List.range_succ, List.range_succ,
        List.countP_append, List.countP_append, List.countP_append]
    rw [List.range_succ, List.countP_append, List.countP_append, List.countP_append]
    simp only [List.countP_cons, List.countP_nil]
    omega

private theorem countP_range_nine_mul (p : Nat → Bool) (N : Nat) :
    (List.range (9 * N)).countP p =
      (List.range N).countP (fun q => p (9 * q)) +
      (List.range N).countP (fun q => p (9 * q + 1)) +
      (List.range N).countP (fun q => p (9 * q + 2)) +
      (List.range N).countP (fun q => p (9 * q + 3)) +
      (List.range N).countP (fun q => p (9 * q + 4)) +
      (List.range N).countP (fun q => p (9 * q + 5)) +
      (List.range N).countP (fun q => p (9 * q + 6)) +
      (List.range N).countP (fun q => p (9 * q + 7)) +
      (List.range N).countP (fun q => p (9 * q + 8)) := by
  have h9 : 9 * N = 3 * (3 * N) := by omega
  rw [h9, countP_range_three_mul9, countP_range_three_mul9, countP_range_three_mul9, countP_range_three_mul9]
  have e0 : (fun q => p (3 * (3 * q))) = (fun q => p (9 * q)) := by funext q; congr 1; omega
  have e1 : (fun q => p (3 * (3 * q) + 1)) = (fun q => p (9 * q + 1)) := by funext q; congr 1; omega
  have e2 : (fun q => p (3 * (3 * q) + 2)) = (fun q => p (9 * q + 2)) := by funext q; congr 1; omega
  have e3 : (fun q => p (3 * (3 * q + 1))) = (fun q => p (9 * q + 3)) := by funext q; congr 1; omega
  have e4 : (fun q => p (3 * (3 * q + 1) + 1)) = (fun q => p (9 * q + 4)) := by funext q; congr 1; omega
  have e5 : (fun q => p (3 * (3 * q + 1) + 2)) = (fun q => p (9 * q + 5)) := by funext q; congr 1; omega
  have e6 : (fun q => p (3 * (3 * q + 2))) = (fun q => p (9 * q + 6)) := by funext q; congr 1; omega
  have e7 : (fun q => p (3 * (3 * q + 2) + 1)) = (fun q => p (9 * q + 7)) := by funext q; congr 1; omega
  have e8 : (fun q => p (3 * (3 * q + 2) + 2)) = (fun q => p (9 * q + 8)) := by funext q; congr 1; omega
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]
  omega

theorem countOddMod18_eq (M_max : Nat) (t1 t3 t5 t7 t9 t11 t13 t15 t17 : CoverTree)
    (hd1  : checkDepth M_max 1 t1  = true) (hd3  : checkDepth M_max 1 t3  = true)
    (hd5  : checkDepth M_max 1 t5  = true) (hd7  : checkDepth M_max 1 t7  = true)
    (hd9  : checkDepth M_max 1 t9  = true) (hd11 : checkDepth M_max 1 t11 = true)
    (hd13 : checkDepth M_max 1 t13 = true) (hd15 : checkDepth M_max 1 t15 = true)
    (hd17 : checkDepth M_max 1 t17 = true) :
    countOddMod18 M_max t1 t3 t5 t7 t9 t11 t13 t15 t17 =
      coverCount M_max 1 t1 + coverCount M_max 1 t3 + coverCount M_max 1 t5 +
      coverCount M_max 1 t7 + coverCount M_max 1 t9 + coverCount M_max 1 t11 +
      coverCount M_max 1 t13 + coverCount M_max 1 t15 + coverCount M_max 1 t17 := by
  unfold countOddMod18
  rw [countP_range_nine_mul]
  have h1 : (List.range (2 ^ (M_max - 1))).countP (fun q => inCoverMod18 t1 t3 t5 t7 t9 t11 t13 t15 t17 (2 * (9 * q) + 1)) =
      countInRange9 M_max 1 1 t1 := by
    unfold countInRange9; congr 1; funext q
    have heq : 2 * (9 * q) + 1 = q * (9 * 2 ^ 1) + 1 := by omega
    have hmod : (q * (9 * 2 ^ 1) + 1) % 18 = 1 := by omega
    rw [heq]; unfold inCoverMod18; rw [hmod]; rfl
  have h3 : (List.range (2 ^ (M_max - 1))).countP (fun q => inCoverMod18 t1 t3 t5 t7 t9 t11 t13 t15 t17 (2 * (9 * q + 1) + 1)) =
      countInRange9 M_max 1 3 t3 := by
    unfold countInRange9; congr 1; funext q
    have heq : 2 * (9 * q + 1) + 1 = q * (9 * 2 ^ 1) + 3 := by omega
    have hmod : (q * (9 * 2 ^ 1) + 3) % 18 = 3 := by omega
    rw [heq]; unfold inCoverMod18; rw [hmod]; rfl
  have h5 : (List.range (2 ^ (M_max - 1))).countP (fun q => inCoverMod18 t1 t3 t5 t7 t9 t11 t13 t15 t17 (2 * (9 * q + 2) + 1)) =
      countInRange9 M_max 1 5 t5 := by
    unfold countInRange9; congr 1; funext q
    have heq : 2 * (9 * q + 2) + 1 = q * (9 * 2 ^ 1) + 5 := by omega
    have hmod : (q * (9 * 2 ^ 1) + 5) % 18 = 5 := by omega
    rw [heq]; unfold inCoverMod18; rw [hmod]; rfl
  have h7 : (List.range (2 ^ (M_max - 1))).countP (fun q => inCoverMod18 t1 t3 t5 t7 t9 t11 t13 t15 t17 (2 * (9 * q + 3) + 1)) =
      countInRange9 M_max 1 7 t7 := by
    unfold countInRange9; congr 1; funext q
    have heq : 2 * (9 * q + 3) + 1 = q * (9 * 2 ^ 1) + 7 := by omega
    have hmod : (q * (9 * 2 ^ 1) + 7) % 18 = 7 := by omega
    rw [heq]; unfold inCoverMod18; rw [hmod]; rfl
  have h9 : (List.range (2 ^ (M_max - 1))).countP (fun q => inCoverMod18 t1 t3 t5 t7 t9 t11 t13 t15 t17 (2 * (9 * q + 4) + 1)) =
      countInRange9 M_max 1 9 t9 := by
    unfold countInRange9; congr 1; funext q
    have heq : 2 * (9 * q + 4) + 1 = q * (9 * 2 ^ 1) + 9 := by omega
    have hmod : (q * (9 * 2 ^ 1) + 9) % 18 = 9 := by omega
    rw [heq]; unfold inCoverMod18; rw [hmod]; rfl
  have h11 : (List.range (2 ^ (M_max - 1))).countP (fun q => inCoverMod18 t1 t3 t5 t7 t9 t11 t13 t15 t17 (2 * (9 * q + 5) + 1)) =
      countInRange9 M_max 1 11 t11 := by
    unfold countInRange9; congr 1; funext q
    have heq : 2 * (9 * q + 5) + 1 = q * (9 * 2 ^ 1) + 11 := by omega
    have hmod : (q * (9 * 2 ^ 1) + 11) % 18 = 11 := by omega
    rw [heq]; unfold inCoverMod18; rw [hmod]; rfl
  have h13 : (List.range (2 ^ (M_max - 1))).countP (fun q => inCoverMod18 t1 t3 t5 t7 t9 t11 t13 t15 t17 (2 * (9 * q + 6) + 1)) =
      countInRange9 M_max 1 13 t13 := by
    unfold countInRange9; congr 1; funext q
    have heq : 2 * (9 * q + 6) + 1 = q * (9 * 2 ^ 1) + 13 := by omega
    have hmod : (q * (9 * 2 ^ 1) + 13) % 18 = 13 := by omega
    rw [heq]; unfold inCoverMod18; rw [hmod]; rfl
  have h15 : (List.range (2 ^ (M_max - 1))).countP (fun q => inCoverMod18 t1 t3 t5 t7 t9 t11 t13 t15 t17 (2 * (9 * q + 7) + 1)) =
      countInRange9 M_max 1 15 t15 := by
    unfold countInRange9; congr 1; funext q
    have heq : 2 * (9 * q + 7) + 1 = q * (9 * 2 ^ 1) + 15 := by omega
    have hmod : (q * (9 * 2 ^ 1) + 15) % 18 = 15 := by omega
    rw [heq]; unfold inCoverMod18; rw [hmod]; rfl
  have h17 : (List.range (2 ^ (M_max - 1))).countP (fun q => inCoverMod18 t1 t3 t5 t7 t9 t11 t13 t15 t17 (2 * (9 * q + 8) + 1)) =
      countInRange9 M_max 1 17 t17 := by
    unfold countInRange9; congr 1; funext q
    have heq : 2 * (9 * q + 8) + 1 = q * (9 * 2 ^ 1) + 17 := by omega
    have hmod : (q * (9 * 2 ^ 1) + 17) % 18 = 17 := by omega
    rw [heq]; unfold inCoverMod18; rw [hmod]; rfl
  rw [h1, h3, h5, h7, h9, h11, h13, h15, h17,
      countInRange9_eq_coverCount t1  M_max 1 1  hd1  (by omega),
      countInRange9_eq_coverCount t3  M_max 1 3  hd3  (by omega),
      countInRange9_eq_coverCount t5  M_max 1 5  hd5  (by omega),
      countInRange9_eq_coverCount t7  M_max 1 7  hd7  (by omega),
      countInRange9_eq_coverCount t9  M_max 1 9  hd9  (by omega),
      countInRange9_eq_coverCount t11 M_max 1 11 hd11 (by omega),
      countInRange9_eq_coverCount t13 M_max 1 13 hd13 (by omega),
      countInRange9_eq_coverCount t15 M_max 1 15 hd15 (by omega),
      countInRange9_eq_coverCount t17 M_max 1 17 hd17 (by omega)]

theorem not_minD_of_inCoverMod18 (M_max : Nat) (t1 t3 t5 t7 t9 t11 t13 t15 t17 : CoverTree)
    (hc1  : checkCover9 1 1  t1  = true) (hd1  : checkDepth M_max 1 t1  = true)
    (hc3  : checkCover9 1 3  t3  = true) (hd3  : checkDepth M_max 1 t3  = true)
    (hc5  : checkCover9 1 5  t5  = true) (hd5  : checkDepth M_max 1 t5  = true)
    (hc7  : checkCover9 1 7  t7  = true) (hd7  : checkDepth M_max 1 t7  = true)
    (hc9  : checkCover9 1 9  t9  = true) (hd9  : checkDepth M_max 1 t9  = true)
    (hc11 : checkCover9 1 11 t11 = true) (hd11 : checkDepth M_max 1 t11 = true)
    (hc13 : checkCover9 1 13 t13 = true) (hd13 : checkDepth M_max 1 t13 = true)
    (hc15 : checkCover9 1 15 t15 = true) (hd15 : checkDepth M_max 1 t15 = true)
    (hc17 : checkCover9 1 17 t17 = true) (hd17 : checkDepth M_max 1 t17 = true)
    (M : AlthoferModel) (n : Nat) (hn : n ≥ 9 * 2 ^ (M_max + 1))
    (hin : inCoverMod18 t1 t3 t5 t7 t9 t11 t13 t15 t17 n = true) : ¬ isMinD M n := by
  unfold inCoverMod18 at hin
  match hm : n % 18 with
  | 1  => simp only [hm] at hin; exact coverTree9_sound t1  1 1  hc1  M n (inCover9_of_inCoverMod9 t1  M_max 1 1  hd1  (by omega) n hn hin)
  | 3  => simp only [hm] at hin; exact coverTree9_sound t3  1 3  hc3  M n (inCover9_of_inCoverMod9 t3  M_max 1 3  hd3  (by omega) n hn hin)
  | 5  => simp only [hm] at hin; exact coverTree9_sound t5  1 5  hc5  M n (inCover9_of_inCoverMod9 t5  M_max 1 5  hd5  (by omega) n hn hin)
  | 7  => simp only [hm] at hin; exact coverTree9_sound t7  1 7  hc7  M n (inCover9_of_inCoverMod9 t7  M_max 1 7  hd7  (by omega) n hn hin)
  | 9  => simp only [hm] at hin; exact coverTree9_sound t9  1 9  hc9  M n (inCover9_of_inCoverMod9 t9  M_max 1 9  hd9  (by omega) n hn hin)
  | 11 => simp only [hm] at hin; exact coverTree9_sound t11 1 11 hc11 M n (inCover9_of_inCoverMod9 t11 M_max 1 11 hd11 (by omega) n hn hin)
  | 13 => simp only [hm] at hin; exact coverTree9_sound t13 1 13 hc13 M n (inCover9_of_inCoverMod9 t13 M_max 1 13 hd13 (by omega) n hn hin)
  | 15 => simp only [hm] at hin; exact coverTree9_sound t15 1 15 hc15 M n (inCover9_of_inCoverMod9 t15 M_max 1 15 hd15 (by omega) n hn hin)
  | 17 => simp only [hm] at hin; exact coverTree9_sound t17 1 17 hc17 M n (inCover9_of_inCoverMod9 t17 M_max 1 17 hd17 (by omega) n hn hin)
  | 0 | 2 | 4 | 6 | 8 | 10 | 12 | 14 | 16 => simp [hm] at hin
  | k + 18 => omega

end AlthoferMod9

#print axioms AlthoferMod9.verifyCertFast9_sound
#print axioms AlthoferMod9.coverTree9_sound
#print axioms AlthoferMod9.countOddMod18_eq
#print axioms AlthoferMod9.not_minD_of_inCoverMod18
