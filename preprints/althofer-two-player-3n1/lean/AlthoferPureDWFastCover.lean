/-
  AlthoferPureDWFastCover.lean — Pure-Kernel Lean 4.36.0 Unconditional Global DW Cover (ZERO < n_0!)
  Certifies 1456 disjoint progressions (max mod 2^17):
  4798 / 65536 = 2399/32768 = 7.3212% of ALL odd n >= 2^18:
    M.val n = .D -> M.val (S_alt n) = .D
  Zero `sorry`, zero `native_decide`, zero custom axioms.
-/
import AlthoferTerras
import AlthoferPureDWFastCoverPart0
import AlthoferPureDWFastCoverPart1
import AlthoferPureDWFastCoverPart2
import AlthoferPureDWFastCoverPart3
import AlthoferPureDWFastCoverPart4
import AlthoferPureDWFastCoverPart5
import AlthoferPureDWFastCoverPart6
import AlthoferPureDWFastCoverPart7
import AlthoferPureDWFastCoverPart8
import AlthoferPureDWFastCoverPart9
import AlthoferPureDWFastCoverPart10
import AlthoferPureDWFastCoverPart11
import AlthoferPureDWFastCoverPart12
import AlthoferPureDWFastCoverPart13
import AlthoferPureDWFastCoverPart14
import AlthoferPureDWFastCoverPart15
import AlthoferPureDWFastCoverPart16
import AlthoferPureDWFastCoverPart17
import AlthoferPureDWFastCoverPart18
import AlthoferPureDWFastCoverPart19
import AlthoferPureDWFastCoverPart20
import AlthoferPureDWFastCoverPart21
import AlthoferPureDWFastCoverPart22
import AlthoferPureDWFastCoverPart23

namespace AlthoferPureDWFastCover
open AlthoferGame AlthoferCert AlthoferFast AlthoferTerras

def fullCover : CoverTree := (.branch (.branch (.branch (.branch (.branch AlthoferPureDWFastCoverPart11.sub_1 AlthoferPureDWFastCoverPart22.sub_33) (.branch AlthoferPureDWFastCoverPart0.sub_17 AlthoferPureDWFastCoverPart16.sub_49)) (.branch (.branch AlthoferPureDWFastCoverPart22.sub_9 AlthoferPureDWFastCoverPart7.sub_41) (.branch AlthoferPureDWFastCoverPart9.sub_25 AlthoferPureDWFastCoverPart18.sub_57))) (.branch (.branch (.branch AlthoferPureDWFastCoverPart15.sub_5 AlthoferPureDWFastCoverPart20.sub_37) (.branch AlthoferPureDWFastCoverPart19.sub_21 AlthoferPureDWFastCoverPart19.sub_53)) (.branch (.branch AlthoferPureDWFastCoverPart20.sub_13 AlthoferPureDWFastCoverPart3.sub_45) (.branch AlthoferPureDWFastCoverPart4.sub_29 AlthoferPureDWFastCoverPart12.sub_61)))) (.branch (.branch (.branch (.branch AlthoferPureDWFastCoverPart13.sub_3 AlthoferPureDWFastCoverPart5.sub_35) (.branch AlthoferPureDWFastCoverPart2.sub_19 AlthoferPureDWFastCoverPart21.sub_51)) (.branch (.branch AlthoferPureDWFastCoverPart19.sub_11 AlthoferPureDWFastCoverPart19.sub_43) (.branch AlthoferPureDWFastCoverPart21.sub_27 AlthoferPureDWFastCoverPart14.sub_59))) (.branch (.branch (.branch AlthoferPureDWFastCoverPart19.sub_7 AlthoferPureDWFastCoverPart8.sub_39) (.branch AlthoferPureDWFastCoverPart6.sub_23 AlthoferPureDWFastCoverPart23.sub_55)) (.branch (.branch AlthoferPureDWFastCoverPart17.sub_15 AlthoferPureDWFastCoverPart1.sub_47) (.branch AlthoferPureDWFastCoverPart23.sub_31 AlthoferPureDWFastCoverPart10.sub_63)))))

theorem fullCover_verified : checkPureDWFastCover 1 1 fullCover = true := by
  simp [fullCover, AlthoferPureDWFastCoverPart11.sub_1_ok, AlthoferPureDWFastCoverPart13.sub_3_ok, AlthoferPureDWFastCoverPart15.sub_5_ok, AlthoferPureDWFastCoverPart19.sub_7_ok, AlthoferPureDWFastCoverPart22.sub_9_ok, AlthoferPureDWFastCoverPart19.sub_11_ok, AlthoferPureDWFastCoverPart20.sub_13_ok, AlthoferPureDWFastCoverPart17.sub_15_ok, AlthoferPureDWFastCoverPart0.sub_17_ok, AlthoferPureDWFastCoverPart2.sub_19_ok, AlthoferPureDWFastCoverPart19.sub_21_ok, AlthoferPureDWFastCoverPart6.sub_23_ok, AlthoferPureDWFastCoverPart9.sub_25_ok, AlthoferPureDWFastCoverPart21.sub_27_ok, AlthoferPureDWFastCoverPart4.sub_29_ok, AlthoferPureDWFastCoverPart23.sub_31_ok, AlthoferPureDWFastCoverPart22.sub_33_ok, AlthoferPureDWFastCoverPart5.sub_35_ok, AlthoferPureDWFastCoverPart20.sub_37_ok, AlthoferPureDWFastCoverPart8.sub_39_ok, AlthoferPureDWFastCoverPart7.sub_41_ok, AlthoferPureDWFastCoverPart19.sub_43_ok, AlthoferPureDWFastCoverPart3.sub_45_ok, AlthoferPureDWFastCoverPart1.sub_47_ok, AlthoferPureDWFastCoverPart16.sub_49_ok, AlthoferPureDWFastCoverPart21.sub_51_ok, AlthoferPureDWFastCoverPart19.sub_53_ok, AlthoferPureDWFastCoverPart23.sub_55_ok, AlthoferPureDWFastCoverPart18.sub_57_ok, AlthoferPureDWFastCoverPart14.sub_59_ok, AlthoferPureDWFastCoverPart12.sub_61_ok, AlthoferPureDWFastCoverPart10.sub_63_ok]

theorem fullCover_depth : checkDepth 17 1 fullCover = true := by
  simp [fullCover, checkDepth, AlthoferPureDWFastCoverPart11.sub_1_depth, AlthoferPureDWFastCoverPart13.sub_3_depth, AlthoferPureDWFastCoverPart15.sub_5_depth, AlthoferPureDWFastCoverPart19.sub_7_depth, AlthoferPureDWFastCoverPart22.sub_9_depth, AlthoferPureDWFastCoverPart19.sub_11_depth, AlthoferPureDWFastCoverPart20.sub_13_depth, AlthoferPureDWFastCoverPart17.sub_15_depth, AlthoferPureDWFastCoverPart0.sub_17_depth, AlthoferPureDWFastCoverPart2.sub_19_depth, AlthoferPureDWFastCoverPart19.sub_21_depth, AlthoferPureDWFastCoverPart6.sub_23_depth, AlthoferPureDWFastCoverPart9.sub_25_depth, AlthoferPureDWFastCoverPart21.sub_27_depth, AlthoferPureDWFastCoverPart4.sub_29_depth, AlthoferPureDWFastCoverPart23.sub_31_depth, AlthoferPureDWFastCoverPart22.sub_33_depth, AlthoferPureDWFastCoverPart5.sub_35_depth, AlthoferPureDWFastCoverPart20.sub_37_depth, AlthoferPureDWFastCoverPart8.sub_39_depth, AlthoferPureDWFastCoverPart7.sub_41_depth, AlthoferPureDWFastCoverPart19.sub_43_depth, AlthoferPureDWFastCoverPart3.sub_45_depth, AlthoferPureDWFastCoverPart1.sub_47_depth, AlthoferPureDWFastCoverPart16.sub_49_depth, AlthoferPureDWFastCoverPart21.sub_51_depth, AlthoferPureDWFastCoverPart19.sub_53_depth, AlthoferPureDWFastCoverPart23.sub_55_depth, AlthoferPureDWFastCoverPart18.sub_57_depth, AlthoferPureDWFastCoverPart14.sub_59_depth, AlthoferPureDWFastCoverPart12.sub_61_depth, AlthoferPureDWFastCoverPart10.sub_63_depth]

theorem fullCover_count : coverCount 17 1 fullCover = 4798 := by
  simp [fullCover, coverCount, AlthoferPureDWFastCoverPart11.sub_1_cnt, AlthoferPureDWFastCoverPart13.sub_3_cnt, AlthoferPureDWFastCoverPart15.sub_5_cnt, AlthoferPureDWFastCoverPart19.sub_7_cnt, AlthoferPureDWFastCoverPart22.sub_9_cnt, AlthoferPureDWFastCoverPart19.sub_11_cnt, AlthoferPureDWFastCoverPart20.sub_13_cnt, AlthoferPureDWFastCoverPart17.sub_15_cnt, AlthoferPureDWFastCoverPart0.sub_17_cnt, AlthoferPureDWFastCoverPart2.sub_19_cnt, AlthoferPureDWFastCoverPart19.sub_21_cnt, AlthoferPureDWFastCoverPart6.sub_23_cnt, AlthoferPureDWFastCoverPart9.sub_25_cnt, AlthoferPureDWFastCoverPart21.sub_27_cnt, AlthoferPureDWFastCoverPart4.sub_29_cnt, AlthoferPureDWFastCoverPart23.sub_31_cnt, AlthoferPureDWFastCoverPart22.sub_33_cnt, AlthoferPureDWFastCoverPart5.sub_35_cnt, AlthoferPureDWFastCoverPart20.sub_37_cnt, AlthoferPureDWFastCoverPart8.sub_39_cnt, AlthoferPureDWFastCoverPart7.sub_41_cnt, AlthoferPureDWFastCoverPart19.sub_43_cnt, AlthoferPureDWFastCoverPart3.sub_45_cnt, AlthoferPureDWFastCoverPart1.sub_47_cnt, AlthoferPureDWFastCoverPart16.sub_49_cnt, AlthoferPureDWFastCoverPart21.sub_51_cnt, AlthoferPureDWFastCoverPart19.sub_53_cnt, AlthoferPureDWFastCoverPart23.sub_55_cnt, AlthoferPureDWFastCoverPart18.sub_57_cnt, AlthoferPureDWFastCoverPart14.sub_59_cnt, AlthoferPureDWFastCoverPart12.sub_61_cnt, AlthoferPureDWFastCoverPart10.sub_63_cnt]

theorem exact_certified_residue_count : countInRange 17 1 1 fullCover = 4798 := by
  rw [countInRange_eq_coverCount fullCover 17 1 1 fullCover_depth (by omega), fullCover_count]

theorem forced_child_of_inCoverMod (M : AlthoferModel) (n : Nat) (hn : n ≥ 2 ^ 18)
    (hin : inCoverMod 1 1 fullCover n = true) (hD : M.val n = .D) : M.val (S_alt n) = .D := by
  have hin' : inCover 1 1 fullCover n = true := inCover_of_inCoverMod fullCover 17 1 1 fullCover_depth (by omega) n hn hin
  exact pureDWFastCover_sound fullCover 1 1 fullCover_verified M n hin' hD

end AlthoferPureDWFastCover

#print axioms AlthoferPureDWFastCover.fullCover_verified
#print axioms AlthoferPureDWFastCover.exact_certified_residue_count
#print axioms AlthoferPureDWFastCover.forced_child_of_inCoverMod
