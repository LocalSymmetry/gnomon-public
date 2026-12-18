/-
  AlthoferPureDGCover.lean — Pure-Kernel Lean 4.36.0 Unconditional Global DG Cover (ZERO < n_0!)
  Certifies 1532 disjoint progressions (max mod 2^17):
  7430 / 65536 = 3715/32768 = 11.3373% of ALL odd n >= 2^18:
    M.val n = .D -> M.val (G_alt n) = .D
  Zero `sorry`, zero `native_decide`, zero custom axioms.
-/
import AlthoferTerras
import AlthoferPureDGCoverPart0
import AlthoferPureDGCoverPart1
import AlthoferPureDGCoverPart2
import AlthoferPureDGCoverPart3
import AlthoferPureDGCoverPart4
import AlthoferPureDGCoverPart5
import AlthoferPureDGCoverPart6
import AlthoferPureDGCoverPart7
import AlthoferPureDGCoverPart8
import AlthoferPureDGCoverPart9
import AlthoferPureDGCoverPart10
import AlthoferPureDGCoverPart11
import AlthoferPureDGCoverPart12
import AlthoferPureDGCoverPart13
import AlthoferPureDGCoverPart14
import AlthoferPureDGCoverPart15
import AlthoferPureDGCoverPart16
import AlthoferPureDGCoverPart17
import AlthoferPureDGCoverPart18
import AlthoferPureDGCoverPart19
import AlthoferPureDGCoverPart20
import AlthoferPureDGCoverPart21
import AlthoferPureDGCoverPart22
import AlthoferPureDGCoverPart23

namespace AlthoferPureDGCover
open AlthoferGame AlthoferCert AlthoferFast AlthoferTerras

def fullCover : CoverTree := (.branch (.branch (.branch (.branch (.branch AlthoferPureDGCoverPart18.sub_1 AlthoferPureDGCoverPart3.sub_33) (.branch AlthoferPureDGCoverPart6.sub_17 AlthoferPureDGCoverPart11.sub_49)) (.branch (.branch AlthoferPureDGCoverPart16.sub_9 AlthoferPureDGCoverPart21.sub_41) (.branch AlthoferPureDGCoverPart13.sub_25 AlthoferPureDGCoverPart23.sub_57))) (.branch (.branch (.branch AlthoferPureDGCoverPart8.sub_5 AlthoferPureDGCoverPart23.sub_37) (.branch AlthoferPureDGCoverPart19.sub_21 AlthoferPureDGCoverPart23.sub_53)) (.branch (.branch AlthoferPureDGCoverPart15.sub_13 AlthoferPureDGCoverPart1.sub_45) (.branch AlthoferPureDGCoverPart21.sub_29 AlthoferPureDGCoverPart5.sub_61)))) (.branch (.branch (.branch (.branch AlthoferPureDGCoverPart4.sub_3 AlthoferPureDGCoverPart20.sub_35) (.branch AlthoferPureDGCoverPart0.sub_19 AlthoferPureDGCoverPart14.sub_51)) (.branch (.branch AlthoferPureDGCoverPart22.sub_11 AlthoferPureDGCoverPart19.sub_43) (.branch AlthoferPureDGCoverPart22.sub_27 AlthoferPureDGCoverPart9.sub_59))) (.branch (.branch (.branch AlthoferPureDGCoverPart22.sub_7 AlthoferPureDGCoverPart12.sub_39) (.branch AlthoferPureDGCoverPart20.sub_23 AlthoferPureDGCoverPart17.sub_55)) (.branch (.branch AlthoferPureDGCoverPart10.sub_15 AlthoferPureDGCoverPart7.sub_47) (.branch AlthoferPureDGCoverPart2.sub_31 AlthoferPureDGCoverPart19.sub_63)))))

theorem fullCover_verified : checkPureDGFastCover 1 1 fullCover = true := by
  simp [fullCover, AlthoferPureDGCoverPart18.sub_1_ok, AlthoferPureDGCoverPart4.sub_3_ok, AlthoferPureDGCoverPart8.sub_5_ok, AlthoferPureDGCoverPart22.sub_7_ok, AlthoferPureDGCoverPart16.sub_9_ok, AlthoferPureDGCoverPart22.sub_11_ok, AlthoferPureDGCoverPart15.sub_13_ok, AlthoferPureDGCoverPart10.sub_15_ok, AlthoferPureDGCoverPart6.sub_17_ok, AlthoferPureDGCoverPart0.sub_19_ok, AlthoferPureDGCoverPart19.sub_21_ok, AlthoferPureDGCoverPart20.sub_23_ok, AlthoferPureDGCoverPart13.sub_25_ok, AlthoferPureDGCoverPart22.sub_27_ok, AlthoferPureDGCoverPart21.sub_29_ok, AlthoferPureDGCoverPart2.sub_31_ok, AlthoferPureDGCoverPart3.sub_33_ok, AlthoferPureDGCoverPart20.sub_35_ok, AlthoferPureDGCoverPart23.sub_37_ok, AlthoferPureDGCoverPart12.sub_39_ok, AlthoferPureDGCoverPart21.sub_41_ok, AlthoferPureDGCoverPart19.sub_43_ok, AlthoferPureDGCoverPart1.sub_45_ok, AlthoferPureDGCoverPart7.sub_47_ok, AlthoferPureDGCoverPart11.sub_49_ok, AlthoferPureDGCoverPart14.sub_51_ok, AlthoferPureDGCoverPart23.sub_53_ok, AlthoferPureDGCoverPart17.sub_55_ok, AlthoferPureDGCoverPart23.sub_57_ok, AlthoferPureDGCoverPart9.sub_59_ok, AlthoferPureDGCoverPart5.sub_61_ok, AlthoferPureDGCoverPart19.sub_63_ok]

theorem fullCover_depth : checkDepth 17 1 fullCover = true := by
  simp [fullCover, checkDepth, AlthoferPureDGCoverPart18.sub_1_depth, AlthoferPureDGCoverPart4.sub_3_depth, AlthoferPureDGCoverPart8.sub_5_depth, AlthoferPureDGCoverPart22.sub_7_depth, AlthoferPureDGCoverPart16.sub_9_depth, AlthoferPureDGCoverPart22.sub_11_depth, AlthoferPureDGCoverPart15.sub_13_depth, AlthoferPureDGCoverPart10.sub_15_depth, AlthoferPureDGCoverPart6.sub_17_depth, AlthoferPureDGCoverPart0.sub_19_depth, AlthoferPureDGCoverPart19.sub_21_depth, AlthoferPureDGCoverPart20.sub_23_depth, AlthoferPureDGCoverPart13.sub_25_depth, AlthoferPureDGCoverPart22.sub_27_depth, AlthoferPureDGCoverPart21.sub_29_depth, AlthoferPureDGCoverPart2.sub_31_depth, AlthoferPureDGCoverPart3.sub_33_depth, AlthoferPureDGCoverPart20.sub_35_depth, AlthoferPureDGCoverPart23.sub_37_depth, AlthoferPureDGCoverPart12.sub_39_depth, AlthoferPureDGCoverPart21.sub_41_depth, AlthoferPureDGCoverPart19.sub_43_depth, AlthoferPureDGCoverPart1.sub_45_depth, AlthoferPureDGCoverPart7.sub_47_depth, AlthoferPureDGCoverPart11.sub_49_depth, AlthoferPureDGCoverPart14.sub_51_depth, AlthoferPureDGCoverPart23.sub_53_depth, AlthoferPureDGCoverPart17.sub_55_depth, AlthoferPureDGCoverPart23.sub_57_depth, AlthoferPureDGCoverPart9.sub_59_depth, AlthoferPureDGCoverPart5.sub_61_depth, AlthoferPureDGCoverPart19.sub_63_depth]

theorem fullCover_count : coverCount 17 1 fullCover = 7430 := by
  simp [fullCover, coverCount, AlthoferPureDGCoverPart18.sub_1_cnt, AlthoferPureDGCoverPart4.sub_3_cnt, AlthoferPureDGCoverPart8.sub_5_cnt, AlthoferPureDGCoverPart22.sub_7_cnt, AlthoferPureDGCoverPart16.sub_9_cnt, AlthoferPureDGCoverPart22.sub_11_cnt, AlthoferPureDGCoverPart15.sub_13_cnt, AlthoferPureDGCoverPart10.sub_15_cnt, AlthoferPureDGCoverPart6.sub_17_cnt, AlthoferPureDGCoverPart0.sub_19_cnt, AlthoferPureDGCoverPart19.sub_21_cnt, AlthoferPureDGCoverPart20.sub_23_cnt, AlthoferPureDGCoverPart13.sub_25_cnt, AlthoferPureDGCoverPart22.sub_27_cnt, AlthoferPureDGCoverPart21.sub_29_cnt, AlthoferPureDGCoverPart2.sub_31_cnt, AlthoferPureDGCoverPart3.sub_33_cnt, AlthoferPureDGCoverPart20.sub_35_cnt, AlthoferPureDGCoverPart23.sub_37_cnt, AlthoferPureDGCoverPart12.sub_39_cnt, AlthoferPureDGCoverPart21.sub_41_cnt, AlthoferPureDGCoverPart19.sub_43_cnt, AlthoferPureDGCoverPart1.sub_45_cnt, AlthoferPureDGCoverPart7.sub_47_cnt, AlthoferPureDGCoverPart11.sub_49_cnt, AlthoferPureDGCoverPart14.sub_51_cnt, AlthoferPureDGCoverPart23.sub_53_cnt, AlthoferPureDGCoverPart17.sub_55_cnt, AlthoferPureDGCoverPart23.sub_57_cnt, AlthoferPureDGCoverPart9.sub_59_cnt, AlthoferPureDGCoverPart5.sub_61_cnt, AlthoferPureDGCoverPart19.sub_63_cnt]

theorem exact_certified_residue_count : countInRange 17 1 1 fullCover = 7430 := by
  rw [countInRange_eq_coverCount fullCover 17 1 1 fullCover_depth (by omega), fullCover_count]

theorem forced_child_of_inCoverMod (M : AlthoferModel) (n : Nat) (hn : n ≥ 2 ^ 18)
    (hin : inCoverMod 1 1 fullCover n = true) (hD : M.val n = .D) : M.val (G_alt n) = .D := by
  have hin' : inCover 1 1 fullCover n = true := inCover_of_inCoverMod fullCover 17 1 1 fullCover_depth (by omega) n hn hin
  exact pureDGFastCover_sound fullCover 1 1 fullCover_verified M n hin' hD

end AlthoferPureDGCover

#print axioms AlthoferPureDGCover.fullCover_verified
#print axioms AlthoferPureDGCover.exact_certified_residue_count
#print axioms AlthoferPureDGCover.forced_child_of_inCoverMod
