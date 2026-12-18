/-
  AlthoferPureDWCover.lean — Master Pure-Kernel Verified Dyadic Cover (pure_dw)
  Classes: 224 disjoint progressions (max mod 2^15 = 32768)
  Exact density: 680 / 16384 = 85/2048 (4.1504% of all odd Nat)
  Verification: 100% PURE Lean 4.36.0 kernel `decide` (ZERO `native_decide`, ZERO `sorry`).
-/

import AlthoferCertChecker
import AlthoferPureDWCoverPart0
import AlthoferPureDWCoverPart1
import AlthoferPureDWCoverPart2
import AlthoferPureDWCoverPart3

namespace AlthoferPureDWCover
open AlthoferGame AlthoferCert

def fullCover : CoverTree :=
  (.branch (.branch (.branch (.branch AlthoferPureDWCoverPart2.shard_1 AlthoferPureDWCoverPart1.shard_17) (.branch AlthoferPureDWCoverPart2.shard_9 AlthoferPureDWCoverPart3.shard_25)) (.branch (.branch AlthoferPureDWCoverPart0.shard_5 AlthoferPureDWCoverPart1.shard_21) (.branch AlthoferPureDWCoverPart2.shard_13 AlthoferPureDWCoverPart1.shard_29))) (.branch (.branch (.branch AlthoferPureDWCoverPart0.shard_3 AlthoferPureDWCoverPart3.shard_19) (.branch AlthoferPureDWCoverPart0.shard_11 AlthoferPureDWCoverPart1.shard_27)) (.branch (.branch AlthoferPureDWCoverPart2.shard_7 AlthoferPureDWCoverPart3.shard_23) (.branch AlthoferPureDWCoverPart0.shard_15 AlthoferPureDWCoverPart3.shard_31))))

theorem fullCover_ok : checkPureDWCover 1 1 fullCover = true := by
  simp [fullCover, checkPureDWCover, AlthoferPureDWCoverPart2.shard_1_ok, AlthoferPureDWCoverPart0.shard_3_ok, AlthoferPureDWCoverPart0.shard_5_ok, AlthoferPureDWCoverPart2.shard_7_ok, AlthoferPureDWCoverPart2.shard_9_ok, AlthoferPureDWCoverPart0.shard_11_ok, AlthoferPureDWCoverPart2.shard_13_ok, AlthoferPureDWCoverPart0.shard_15_ok, AlthoferPureDWCoverPart1.shard_17_ok, AlthoferPureDWCoverPart3.shard_19_ok, AlthoferPureDWCoverPart1.shard_21_ok, AlthoferPureDWCoverPart3.shard_23_ok, AlthoferPureDWCoverPart3.shard_25_ok, AlthoferPureDWCoverPart1.shard_27_ok, AlthoferPureDWCoverPart1.shard_29_ok, AlthoferPureDWCoverPart3.shard_31_ok]

theorem fullCover_depth : checkDepth 15 1 fullCover = true := by
  simp [fullCover, checkDepth, AlthoferPureDWCoverPart2.shard_1_depth, AlthoferPureDWCoverPart0.shard_3_depth, AlthoferPureDWCoverPart0.shard_5_depth, AlthoferPureDWCoverPart2.shard_7_depth, AlthoferPureDWCoverPart2.shard_9_depth, AlthoferPureDWCoverPart0.shard_11_depth, AlthoferPureDWCoverPart2.shard_13_depth, AlthoferPureDWCoverPart0.shard_15_depth, AlthoferPureDWCoverPart1.shard_17_depth, AlthoferPureDWCoverPart3.shard_19_depth, AlthoferPureDWCoverPart1.shard_21_depth, AlthoferPureDWCoverPart3.shard_23_depth, AlthoferPureDWCoverPart3.shard_25_depth, AlthoferPureDWCoverPart1.shard_27_depth, AlthoferPureDWCoverPart1.shard_29_depth, AlthoferPureDWCoverPart3.shard_31_depth]

theorem fullCover_count : coverCount 15 1 fullCover = 680 := by
  simp [fullCover, coverCount, AlthoferPureDWCoverPart2.shard_1_cnt, AlthoferPureDWCoverPart0.shard_3_cnt, AlthoferPureDWCoverPart0.shard_5_cnt, AlthoferPureDWCoverPart2.shard_7_cnt, AlthoferPureDWCoverPart2.shard_9_cnt, AlthoferPureDWCoverPart0.shard_11_cnt, AlthoferPureDWCoverPart2.shard_13_cnt, AlthoferPureDWCoverPart0.shard_15_cnt, AlthoferPureDWCoverPart1.shard_17_cnt, AlthoferPureDWCoverPart3.shard_19_cnt, AlthoferPureDWCoverPart1.shard_21_cnt, AlthoferPureDWCoverPart3.shard_23_cnt, AlthoferPureDWCoverPart3.shard_25_cnt, AlthoferPureDWCoverPart1.shard_27_cnt, AlthoferPureDWCoverPart1.shard_29_cnt, AlthoferPureDWCoverPart3.shard_31_cnt]

theorem exact_excluded_residue_count :
    countInRange 15 1 1 fullCover = 680 := by
  rw [countInRange_eq_coverCount fullCover 15 1 1 fullCover_depth (by omega)]
  exact fullCover_count

theorem forced_descent_of_inCoverMod (M : AlthoferModel) (n : Nat)
    (hn : n ≥ 2 ^ 16) (hin : inCoverMod 1 1 fullCover n = true)
    (hD : M.val n = .D) : M.val (S_alt n) = .D := by
  have hin' := inCover_of_inCoverMod fullCover 15 1 1 fullCover_depth (by omega) n hn hin
  exact pureDWCoverTree_sound fullCover 1 1 fullCover_ok M n hin' hD

end AlthoferPureDWCover

#print axioms AlthoferPureDWCover.exact_excluded_residue_count
#print axioms AlthoferPureDWCover.forced_descent_of_inCoverMod
