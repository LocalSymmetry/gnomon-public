/-
  AlthoferHalfCover.lean — Master Pure-Kernel Verified (> 50%!) (2, 3)-Adic Universal min(D)-Exclusion Cover
  Classes: 3526 structurally disjoint progressions (max mod 3 * 2^15 = 98304)
  Exact density: 24650 / 49152 = 12325/24576 (50.1506% > 50% of ALL odd Nat!)
  Verification: 100% PURE Lean 4.36.0 kernel `by decide` via bit-packed `AlthoferBackward`
                (ZERO `native_decide`, ZERO `sorry`, ZERO custom axioms).
-/

import AlthoferBackward
import AlthoferHalfCoverPart0
import AlthoferHalfCoverPart1
import AlthoferHalfCoverPart2
import AlthoferHalfCoverPart3
import AlthoferHalfCoverPart4
import AlthoferHalfCoverPart5
import AlthoferHalfCoverPart6
import AlthoferHalfCoverPart7
import AlthoferHalfCoverPart8
import AlthoferHalfCoverPart9
import AlthoferHalfCoverPart10
import AlthoferHalfCoverPart11
import AlthoferHalfCoverPart12
import AlthoferHalfCoverPart13
import AlthoferHalfCoverPart14
import AlthoferHalfCoverPart15
import AlthoferHalfCoverPart16
import AlthoferHalfCoverPart17
import AlthoferHalfCoverPart18
import AlthoferHalfCoverPart19
import AlthoferHalfCoverPart20
import AlthoferHalfCoverPart21
import AlthoferHalfCoverPart22
import AlthoferHalfCoverPart23

namespace AlthoferHalfCover
open AlthoferGame AlthoferCert AlthoferFast AlthoferBackward

def cover1 : CoverTree :=
  (.branch (.branch (.branch (.branch AlthoferHalfCoverPart12.shard_1 AlthoferHalfCoverPart15.shard_49) (.branch AlthoferHalfCoverPart2.shard_25 AlthoferHalfCoverPart4.shard_73)) (.branch (.branch AlthoferHalfCoverPart11.shard_13 AlthoferHalfCoverPart19.shard_61) (.branch AlthoferHalfCoverPart21.shard_37 AlthoferHalfCoverPart15.shard_85))) (.branch (.branch (.branch AlthoferHalfCoverPart0.shard_7 AlthoferHalfCoverPart5.shard_55) (.branch AlthoferHalfCoverPart8.shard_31 AlthoferHalfCoverPart16.shard_79)) (.branch (.branch AlthoferHalfCoverPart8.shard_19 AlthoferHalfCoverPart20.shard_67) (.branch AlthoferHalfCoverPart4.shard_43 AlthoferHalfCoverPart20.shard_91))))
theorem cover1_ok : checkCover3 1 1 cover1 = true := by
  simp [cover1, AlthoferHalfCoverPart12.shard_1_ok, AlthoferHalfCoverPart0.shard_7_ok, AlthoferHalfCoverPart11.shard_13_ok, AlthoferHalfCoverPart8.shard_19_ok, AlthoferHalfCoverPart2.shard_25_ok, AlthoferHalfCoverPart8.shard_31_ok, AlthoferHalfCoverPart21.shard_37_ok, AlthoferHalfCoverPart4.shard_43_ok, AlthoferHalfCoverPart15.shard_49_ok, AlthoferHalfCoverPart5.shard_55_ok, AlthoferHalfCoverPart19.shard_61_ok, AlthoferHalfCoverPart20.shard_67_ok, AlthoferHalfCoverPart4.shard_73_ok, AlthoferHalfCoverPart16.shard_79_ok, AlthoferHalfCoverPart15.shard_85_ok, AlthoferHalfCoverPart20.shard_91_ok]
theorem cover1_depth : checkDepth 15 1 cover1 = true := by
  simp [cover1, checkDepth, AlthoferHalfCoverPart12.shard_1_depth, AlthoferHalfCoverPart0.shard_7_depth, AlthoferHalfCoverPart11.shard_13_depth, AlthoferHalfCoverPart8.shard_19_depth, AlthoferHalfCoverPart2.shard_25_depth, AlthoferHalfCoverPart8.shard_31_depth, AlthoferHalfCoverPart21.shard_37_depth, AlthoferHalfCoverPart4.shard_43_depth, AlthoferHalfCoverPart15.shard_49_depth, AlthoferHalfCoverPart5.shard_55_depth, AlthoferHalfCoverPart19.shard_61_depth, AlthoferHalfCoverPart20.shard_67_depth, AlthoferHalfCoverPart4.shard_73_depth, AlthoferHalfCoverPart16.shard_79_depth, AlthoferHalfCoverPart15.shard_85_depth, AlthoferHalfCoverPart20.shard_91_depth]
theorem cover1_cnt : coverCount 15 1 cover1 = 8571 := by
  simp [cover1, coverCount, AlthoferHalfCoverPart12.shard_1_cnt, AlthoferHalfCoverPart0.shard_7_cnt, AlthoferHalfCoverPart11.shard_13_cnt, AlthoferHalfCoverPart8.shard_19_cnt, AlthoferHalfCoverPart2.shard_25_cnt, AlthoferHalfCoverPart8.shard_31_cnt, AlthoferHalfCoverPart21.shard_37_cnt, AlthoferHalfCoverPart4.shard_43_cnt, AlthoferHalfCoverPart15.shard_49_cnt, AlthoferHalfCoverPart5.shard_55_cnt, AlthoferHalfCoverPart19.shard_61_cnt, AlthoferHalfCoverPart20.shard_67_cnt, AlthoferHalfCoverPart4.shard_73_cnt, AlthoferHalfCoverPart16.shard_79_cnt, AlthoferHalfCoverPart15.shard_85_cnt, AlthoferHalfCoverPart20.shard_91_cnt]

def cover3 : CoverTree :=
  (.branch (.branch (.branch (.branch AlthoferHalfCoverPart16.shard_3 AlthoferHalfCoverPart7.shard_51) (.branch AlthoferHalfCoverPart22.shard_27 AlthoferHalfCoverPart23.shard_75)) (.branch (.branch AlthoferHalfCoverPart12.shard_15 AlthoferHalfCoverPart7.shard_63) (.branch AlthoferHalfCoverPart10.shard_39 AlthoferHalfCoverPart5.shard_87))) (.branch (.branch (.branch AlthoferHalfCoverPart4.shard_9 AlthoferHalfCoverPart11.shard_57) (.branch AlthoferHalfCoverPart6.shard_33 AlthoferHalfCoverPart13.shard_81)) (.branch (.branch AlthoferHalfCoverPart22.shard_21 AlthoferHalfCoverPart23.shard_69) (.branch AlthoferHalfCoverPart6.shard_45 AlthoferHalfCoverPart17.shard_93))))
theorem cover3_ok : checkCover3 1 3 cover3 = true := by
  simp [cover3, AlthoferHalfCoverPart16.shard_3_ok, AlthoferHalfCoverPart4.shard_9_ok, AlthoferHalfCoverPart12.shard_15_ok, AlthoferHalfCoverPart22.shard_21_ok, AlthoferHalfCoverPart22.shard_27_ok, AlthoferHalfCoverPart6.shard_33_ok, AlthoferHalfCoverPart10.shard_39_ok, AlthoferHalfCoverPart6.shard_45_ok, AlthoferHalfCoverPart7.shard_51_ok, AlthoferHalfCoverPart11.shard_57_ok, AlthoferHalfCoverPart7.shard_63_ok, AlthoferHalfCoverPart23.shard_69_ok, AlthoferHalfCoverPart23.shard_75_ok, AlthoferHalfCoverPart13.shard_81_ok, AlthoferHalfCoverPart5.shard_87_ok, AlthoferHalfCoverPart17.shard_93_ok]
theorem cover3_depth : checkDepth 15 1 cover3 = true := by
  simp [cover3, checkDepth, AlthoferHalfCoverPart16.shard_3_depth, AlthoferHalfCoverPart4.shard_9_depth, AlthoferHalfCoverPart12.shard_15_depth, AlthoferHalfCoverPart22.shard_21_depth, AlthoferHalfCoverPart22.shard_27_depth, AlthoferHalfCoverPart6.shard_33_depth, AlthoferHalfCoverPart10.shard_39_depth, AlthoferHalfCoverPart6.shard_45_depth, AlthoferHalfCoverPart7.shard_51_depth, AlthoferHalfCoverPart11.shard_57_depth, AlthoferHalfCoverPart7.shard_63_depth, AlthoferHalfCoverPart23.shard_69_depth, AlthoferHalfCoverPart23.shard_75_depth, AlthoferHalfCoverPart13.shard_81_depth, AlthoferHalfCoverPart5.shard_87_depth, AlthoferHalfCoverPart17.shard_93_depth]
theorem cover3_cnt : coverCount 15 1 cover3 = 7508 := by
  simp [cover3, coverCount, AlthoferHalfCoverPart16.shard_3_cnt, AlthoferHalfCoverPart4.shard_9_cnt, AlthoferHalfCoverPart12.shard_15_cnt, AlthoferHalfCoverPart22.shard_21_cnt, AlthoferHalfCoverPart22.shard_27_cnt, AlthoferHalfCoverPart6.shard_33_cnt, AlthoferHalfCoverPart10.shard_39_cnt, AlthoferHalfCoverPart6.shard_45_cnt, AlthoferHalfCoverPart7.shard_51_cnt, AlthoferHalfCoverPart11.shard_57_cnt, AlthoferHalfCoverPart7.shard_63_cnt, AlthoferHalfCoverPart23.shard_69_cnt, AlthoferHalfCoverPart23.shard_75_cnt, AlthoferHalfCoverPart13.shard_81_cnt, AlthoferHalfCoverPart5.shard_87_cnt, AlthoferHalfCoverPart17.shard_93_cnt]

def cover5 : CoverTree :=
  (.branch (.branch (.branch (.branch AlthoferHalfCoverPart19.shard_5 AlthoferHalfCoverPart5.shard_53) (.branch AlthoferHalfCoverPart18.shard_29 AlthoferHalfCoverPart9.shard_77)) (.branch (.branch AlthoferHalfCoverPart17.shard_17 AlthoferHalfCoverPart9.shard_65) (.branch AlthoferHalfCoverPart4.shard_41 AlthoferHalfCoverPart1.shard_89))) (.branch (.branch (.branch AlthoferHalfCoverPart14.shard_11 AlthoferHalfCoverPart18.shard_59) (.branch AlthoferHalfCoverPart21.shard_35 AlthoferHalfCoverPart10.shard_83)) (.branch (.branch AlthoferHalfCoverPart5.shard_23 AlthoferHalfCoverPart3.shard_71) (.branch AlthoferHalfCoverPart14.shard_47 AlthoferHalfCoverPart13.shard_95))))
theorem cover5_ok : checkCover3 1 5 cover5 = true := by
  simp [cover5, AlthoferHalfCoverPart19.shard_5_ok, AlthoferHalfCoverPart14.shard_11_ok, AlthoferHalfCoverPart17.shard_17_ok, AlthoferHalfCoverPart5.shard_23_ok, AlthoferHalfCoverPart18.shard_29_ok, AlthoferHalfCoverPart21.shard_35_ok, AlthoferHalfCoverPart4.shard_41_ok, AlthoferHalfCoverPart14.shard_47_ok, AlthoferHalfCoverPart5.shard_53_ok, AlthoferHalfCoverPart18.shard_59_ok, AlthoferHalfCoverPart9.shard_65_ok, AlthoferHalfCoverPart3.shard_71_ok, AlthoferHalfCoverPart9.shard_77_ok, AlthoferHalfCoverPart10.shard_83_ok, AlthoferHalfCoverPart1.shard_89_ok, AlthoferHalfCoverPart13.shard_95_ok]
theorem cover5_depth : checkDepth 15 1 cover5 = true := by
  simp [cover5, checkDepth, AlthoferHalfCoverPart19.shard_5_depth, AlthoferHalfCoverPart14.shard_11_depth, AlthoferHalfCoverPart17.shard_17_depth, AlthoferHalfCoverPart5.shard_23_depth, AlthoferHalfCoverPart18.shard_29_depth, AlthoferHalfCoverPart21.shard_35_depth, AlthoferHalfCoverPart4.shard_41_depth, AlthoferHalfCoverPart14.shard_47_depth, AlthoferHalfCoverPart5.shard_53_depth, AlthoferHalfCoverPart18.shard_59_depth, AlthoferHalfCoverPart9.shard_65_depth, AlthoferHalfCoverPart3.shard_71_depth, AlthoferHalfCoverPart9.shard_77_depth, AlthoferHalfCoverPart10.shard_83_depth, AlthoferHalfCoverPart1.shard_89_depth, AlthoferHalfCoverPart13.shard_95_depth]
theorem cover5_cnt : coverCount 15 1 cover5 = 8571 := by
  simp [cover5, coverCount, AlthoferHalfCoverPart19.shard_5_cnt, AlthoferHalfCoverPart14.shard_11_cnt, AlthoferHalfCoverPart17.shard_17_cnt, AlthoferHalfCoverPart5.shard_23_cnt, AlthoferHalfCoverPart18.shard_29_cnt, AlthoferHalfCoverPart21.shard_35_cnt, AlthoferHalfCoverPart4.shard_41_cnt, AlthoferHalfCoverPart14.shard_47_cnt, AlthoferHalfCoverPart5.shard_53_cnt, AlthoferHalfCoverPart18.shard_59_cnt, AlthoferHalfCoverPart9.shard_65_cnt, AlthoferHalfCoverPart3.shard_71_cnt, AlthoferHalfCoverPart9.shard_77_cnt, AlthoferHalfCoverPart10.shard_83_cnt, AlthoferHalfCoverPart1.shard_89_cnt, AlthoferHalfCoverPart13.shard_95_cnt]

theorem exact_excluded_odd_count :
    countOddMod6 15 cover1 cover3 cover5 = 24650 := by
  rw [countOddMod6_eq 15 cover1 cover3 cover5 cover1_depth cover3_depth cover5_depth,
      cover1_cnt, cover3_cnt, cover5_cnt]

theorem strictly_more_than_half :
    2 * countOddMod6 15 cover1 cover3 cover5 > 3 * 2 ^ (15 - 1) := by
  rw [exact_excluded_odd_count]; decide

theorem not_minD_of_inCoverMod6_half (M : AlthoferModel) (n : Nat)
    (hn : n ≥ 3 * 2 ^ 16)
    (hin : inCoverMod6 cover1 cover3 cover5 n = true) : ¬ isMinD M n :=
  not_minD_of_inCoverMod6 15 cover1 cover3 cover5
    cover1_ok cover1_depth cover3_ok cover3_depth cover5_ok cover5_depth M n hn hin

end AlthoferHalfCover

#print axioms AlthoferHalfCover.exact_excluded_odd_count
#print axioms AlthoferHalfCover.strictly_more_than_half
#print axioms AlthoferHalfCover.not_minD_of_inCoverMod6_half
