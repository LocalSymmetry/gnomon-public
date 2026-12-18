/-
  AlthoferForcedDescentCover.lean — Pure-Kernel Lean 4.36.0 Unconditional Multi-Step Strict Forced Descent!
  ZERO < n_0 assumption! Certifies 2334 structurally disjoint dyadic progressions (max mod 2^17)
  covering 19592 / 65536 = 2449/8192 = 29.8950% of ALL odd integers n >= 2^34:
    M.val n = .D -> ∃ y, y % 2 = 1 ∧ y < n ∧ M.val y = .D
  Zero `sorry`, zero `native_decide`, zero custom axioms.
-/
import AlthoferTerras
import AlthoferForcedDescentCoverPart0
import AlthoferForcedDescentCoverPart1
import AlthoferForcedDescentCoverPart2
import AlthoferForcedDescentCoverPart3
import AlthoferForcedDescentCoverPart4
import AlthoferForcedDescentCoverPart5
import AlthoferForcedDescentCoverPart6
import AlthoferForcedDescentCoverPart7
import AlthoferForcedDescentCoverPart8
import AlthoferForcedDescentCoverPart9
import AlthoferForcedDescentCoverPart10
import AlthoferForcedDescentCoverPart11
import AlthoferForcedDescentCoverPart12
import AlthoferForcedDescentCoverPart13
import AlthoferForcedDescentCoverPart14
import AlthoferForcedDescentCoverPart15
import AlthoferForcedDescentCoverPart16
import AlthoferForcedDescentCoverPart17
import AlthoferForcedDescentCoverPart18
import AlthoferForcedDescentCoverPart19
import AlthoferForcedDescentCoverPart20
import AlthoferForcedDescentCoverPart21
import AlthoferForcedDescentCoverPart22
import AlthoferForcedDescentCoverPart23

namespace AlthoferForcedDescentCover
open AlthoferGame AlthoferCert AlthoferFast AlthoferTerras

def fullCover : CoverTree := (.branch (.branch (.branch (.branch (.branch AlthoferForcedDescentCoverPart5.sub_1 AlthoferForcedDescentCoverPart22.sub_33) (.branch AlthoferForcedDescentCoverPart7.sub_17 AlthoferForcedDescentCoverPart3.sub_49)) (.branch (.branch AlthoferForcedDescentCoverPart20.sub_9 AlthoferForcedDescentCoverPart19.sub_41) (.branch AlthoferForcedDescentCoverPart0.sub_25 AlthoferForcedDescentCoverPart18.sub_57))) (.branch (.branch (.branch AlthoferForcedDescentCoverPart12.sub_5 AlthoferForcedDescentCoverPart9.sub_37) (.branch AlthoferForcedDescentCoverPart23.sub_21 AlthoferForcedDescentCoverPart22.sub_53)) (.branch (.branch AlthoferForcedDescentCoverPart17.sub_13 AlthoferForcedDescentCoverPart15.sub_45) (.branch AlthoferForcedDescentCoverPart20.sub_29 AlthoferForcedDescentCoverPart10.sub_61)))) (.branch (.branch (.branch (.branch AlthoferForcedDescentCoverPart11.sub_3 AlthoferForcedDescentCoverPart21.sub_35) (.branch AlthoferForcedDescentCoverPart14.sub_19 AlthoferForcedDescentCoverPart16.sub_51)) (.branch (.branch AlthoferForcedDescentCoverPart23.sub_11 AlthoferForcedDescentCoverPart23.sub_43) (.branch AlthoferForcedDescentCoverPart8.sub_27 AlthoferForcedDescentCoverPart13.sub_59))) (.branch (.branch (.branch AlthoferForcedDescentCoverPart19.sub_7 AlthoferForcedDescentCoverPart1.sub_39) (.branch AlthoferForcedDescentCoverPart21.sub_23 AlthoferForcedDescentCoverPart18.sub_55)) (.branch (.branch AlthoferForcedDescentCoverPart2.sub_15 AlthoferForcedDescentCoverPart6.sub_47) (.branch AlthoferForcedDescentCoverPart23.sub_31 AlthoferForcedDescentCoverPart4.sub_63)))))

theorem fullCover_verified : checkForcedDescCover 1 1 fullCover = true := by
  simp [fullCover, AlthoferForcedDescentCoverPart5.sub_1_ok, AlthoferForcedDescentCoverPart11.sub_3_ok, AlthoferForcedDescentCoverPart12.sub_5_ok, AlthoferForcedDescentCoverPart19.sub_7_ok, AlthoferForcedDescentCoverPart20.sub_9_ok, AlthoferForcedDescentCoverPart23.sub_11_ok, AlthoferForcedDescentCoverPart17.sub_13_ok, AlthoferForcedDescentCoverPart2.sub_15_ok, AlthoferForcedDescentCoverPart7.sub_17_ok, AlthoferForcedDescentCoverPart14.sub_19_ok, AlthoferForcedDescentCoverPart23.sub_21_ok, AlthoferForcedDescentCoverPart21.sub_23_ok, AlthoferForcedDescentCoverPart0.sub_25_ok, AlthoferForcedDescentCoverPart8.sub_27_ok, AlthoferForcedDescentCoverPart20.sub_29_ok, AlthoferForcedDescentCoverPart23.sub_31_ok, AlthoferForcedDescentCoverPart22.sub_33_ok, AlthoferForcedDescentCoverPart21.sub_35_ok, AlthoferForcedDescentCoverPart9.sub_37_ok, AlthoferForcedDescentCoverPart1.sub_39_ok, AlthoferForcedDescentCoverPart19.sub_41_ok, AlthoferForcedDescentCoverPart23.sub_43_ok, AlthoferForcedDescentCoverPart15.sub_45_ok, AlthoferForcedDescentCoverPart6.sub_47_ok, AlthoferForcedDescentCoverPart3.sub_49_ok, AlthoferForcedDescentCoverPart16.sub_51_ok, AlthoferForcedDescentCoverPart22.sub_53_ok, AlthoferForcedDescentCoverPart18.sub_55_ok, AlthoferForcedDescentCoverPart18.sub_57_ok, AlthoferForcedDescentCoverPart13.sub_59_ok, AlthoferForcedDescentCoverPart10.sub_61_ok, AlthoferForcedDescentCoverPart4.sub_63_ok]

theorem fullCover_depth : checkDepth 17 1 fullCover = true := by
  simp [fullCover, checkDepth, AlthoferForcedDescentCoverPart5.sub_1_depth, AlthoferForcedDescentCoverPart11.sub_3_depth, AlthoferForcedDescentCoverPart12.sub_5_depth, AlthoferForcedDescentCoverPart19.sub_7_depth, AlthoferForcedDescentCoverPart20.sub_9_depth, AlthoferForcedDescentCoverPart23.sub_11_depth, AlthoferForcedDescentCoverPart17.sub_13_depth, AlthoferForcedDescentCoverPart2.sub_15_depth, AlthoferForcedDescentCoverPart7.sub_17_depth, AlthoferForcedDescentCoverPart14.sub_19_depth, AlthoferForcedDescentCoverPart23.sub_21_depth, AlthoferForcedDescentCoverPart21.sub_23_depth, AlthoferForcedDescentCoverPart0.sub_25_depth, AlthoferForcedDescentCoverPart8.sub_27_depth, AlthoferForcedDescentCoverPart20.sub_29_depth, AlthoferForcedDescentCoverPart23.sub_31_depth, AlthoferForcedDescentCoverPart22.sub_33_depth, AlthoferForcedDescentCoverPart21.sub_35_depth, AlthoferForcedDescentCoverPart9.sub_37_depth, AlthoferForcedDescentCoverPart1.sub_39_depth, AlthoferForcedDescentCoverPart19.sub_41_depth, AlthoferForcedDescentCoverPart23.sub_43_depth, AlthoferForcedDescentCoverPart15.sub_45_depth, AlthoferForcedDescentCoverPart6.sub_47_depth, AlthoferForcedDescentCoverPart3.sub_49_depth, AlthoferForcedDescentCoverPart16.sub_51_depth, AlthoferForcedDescentCoverPart22.sub_53_depth, AlthoferForcedDescentCoverPart18.sub_55_depth, AlthoferForcedDescentCoverPart18.sub_57_depth, AlthoferForcedDescentCoverPart13.sub_59_depth, AlthoferForcedDescentCoverPart10.sub_61_depth, AlthoferForcedDescentCoverPart4.sub_63_depth]

theorem fullCover_maxMod : coverMaxMod 1 fullCover ≤ 17 := by
  simp [fullCover, coverMaxMod, Nat.max_le, AlthoferForcedDescentCoverPart5.sub_1_maxMod, AlthoferForcedDescentCoverPart11.sub_3_maxMod, AlthoferForcedDescentCoverPart12.sub_5_maxMod, AlthoferForcedDescentCoverPart19.sub_7_maxMod, AlthoferForcedDescentCoverPart20.sub_9_maxMod, AlthoferForcedDescentCoverPart23.sub_11_maxMod, AlthoferForcedDescentCoverPart17.sub_13_maxMod, AlthoferForcedDescentCoverPart2.sub_15_maxMod, AlthoferForcedDescentCoverPart7.sub_17_maxMod, AlthoferForcedDescentCoverPart14.sub_19_maxMod, AlthoferForcedDescentCoverPart23.sub_21_maxMod, AlthoferForcedDescentCoverPart21.sub_23_maxMod, AlthoferForcedDescentCoverPart0.sub_25_maxMod, AlthoferForcedDescentCoverPart8.sub_27_maxMod, AlthoferForcedDescentCoverPart20.sub_29_maxMod, AlthoferForcedDescentCoverPart23.sub_31_maxMod, AlthoferForcedDescentCoverPart22.sub_33_maxMod, AlthoferForcedDescentCoverPart21.sub_35_maxMod, AlthoferForcedDescentCoverPart9.sub_37_maxMod, AlthoferForcedDescentCoverPart1.sub_39_maxMod, AlthoferForcedDescentCoverPart19.sub_41_maxMod, AlthoferForcedDescentCoverPart23.sub_43_maxMod, AlthoferForcedDescentCoverPart15.sub_45_maxMod, AlthoferForcedDescentCoverPart6.sub_47_maxMod, AlthoferForcedDescentCoverPart3.sub_49_maxMod, AlthoferForcedDescentCoverPart16.sub_51_maxMod, AlthoferForcedDescentCoverPart22.sub_53_maxMod, AlthoferForcedDescentCoverPart18.sub_55_maxMod, AlthoferForcedDescentCoverPart18.sub_57_maxMod, AlthoferForcedDescentCoverPart13.sub_59_maxMod, AlthoferForcedDescentCoverPart10.sub_61_maxMod, AlthoferForcedDescentCoverPart4.sub_63_maxMod]

theorem fullCover_count : coverCount 17 1 fullCover = 19592 := by
  simp [fullCover, coverCount, AlthoferForcedDescentCoverPart5.sub_1_cnt, AlthoferForcedDescentCoverPart11.sub_3_cnt, AlthoferForcedDescentCoverPart12.sub_5_cnt, AlthoferForcedDescentCoverPart19.sub_7_cnt, AlthoferForcedDescentCoverPart20.sub_9_cnt, AlthoferForcedDescentCoverPart23.sub_11_cnt, AlthoferForcedDescentCoverPart17.sub_13_cnt, AlthoferForcedDescentCoverPart2.sub_15_cnt, AlthoferForcedDescentCoverPart7.sub_17_cnt, AlthoferForcedDescentCoverPart14.sub_19_cnt, AlthoferForcedDescentCoverPart23.sub_21_cnt, AlthoferForcedDescentCoverPart21.sub_23_cnt, AlthoferForcedDescentCoverPart0.sub_25_cnt, AlthoferForcedDescentCoverPart8.sub_27_cnt, AlthoferForcedDescentCoverPart20.sub_29_cnt, AlthoferForcedDescentCoverPart23.sub_31_cnt, AlthoferForcedDescentCoverPart22.sub_33_cnt, AlthoferForcedDescentCoverPart21.sub_35_cnt, AlthoferForcedDescentCoverPart9.sub_37_cnt, AlthoferForcedDescentCoverPart1.sub_39_cnt, AlthoferForcedDescentCoverPart19.sub_41_cnt, AlthoferForcedDescentCoverPart23.sub_43_cnt, AlthoferForcedDescentCoverPart15.sub_45_cnt, AlthoferForcedDescentCoverPart6.sub_47_cnt, AlthoferForcedDescentCoverPart3.sub_49_cnt, AlthoferForcedDescentCoverPart16.sub_51_cnt, AlthoferForcedDescentCoverPart22.sub_53_cnt, AlthoferForcedDescentCoverPart18.sub_55_cnt, AlthoferForcedDescentCoverPart18.sub_57_cnt, AlthoferForcedDescentCoverPart13.sub_59_cnt, AlthoferForcedDescentCoverPart10.sub_61_cnt, AlthoferForcedDescentCoverPart4.sub_63_cnt]

theorem exact_forced_descent_count : countInRange 17 1 1 fullCover = 19592 := by
  rw [countInRange_eq_coverCount fullCover 17 1 1 fullCover_depth (by omega), fullCover_count]

theorem strictly_over_one_quarter : 4 * countInRange 17 1 1 fullCover > 2 ^ (17 - 1) := by
  rw [exact_forced_descent_count]; omega

theorem strictly_over_two_sevenths : 7 * countInRange 17 1 1 fullCover > 2 * 2 ^ (17 - 1) := by
  rw [exact_forced_descent_count]; omega

theorem forced_descent_of_inCoverMod (M : AlthoferModel) (n : Nat) (hn : n ≥ 2 ^ 34)
    (hin : inCoverMod 1 1 fullCover n = true) (hD : M.val n = .D) :
    ∃ y, y % 2 = 1 ∧ y < n ∧ M.val y = .D := by
  have hn2 : n ≥ 2 ^ (17 + 1) := by
    have : 2 ^ (17 + 1) ≤ 2 ^ 34 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hin' : inCover 1 1 fullCover n = true := inCover_of_inCoverMod fullCover 17 1 1 fullCover_depth (by omega) n hn2 hin
  exact forcedDescCover_sound fullCover 1 1 17 fullCover_maxMod fullCover_verified M n hn hin' hD

theorem not_minD_of_forcedDescentMod (M : AlthoferModel) (n : Nat) (hn : n ≥ 2 ^ 34)
    (hin : inCoverMod 1 1 fullCover n = true) : ¬ isMinD M n := by
  intro ⟨hD, hmin⟩
  rcases forced_descent_of_inCoverMod M n hn hin hD with ⟨y, hy_odd, hy_lt, hy_D⟩
  exact hmin y hy_odd hy_lt hy_D

end AlthoferForcedDescentCover

#print axioms AlthoferForcedDescentCover.fullCover_verified
#print axioms AlthoferForcedDescentCover.exact_forced_descent_count
#print axioms AlthoferForcedDescentCover.strictly_over_one_quarter
#print axioms AlthoferForcedDescentCover.strictly_over_two_sevenths
#print axioms AlthoferForcedDescentCover.forced_descent_of_inCoverMod
#print axioms AlthoferForcedDescentCover.not_minD_of_forcedDescentMod
