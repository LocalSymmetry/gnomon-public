/-
  AlthoferSixtyCover.lean — Master Pure-Kernel Verified (> 60% = > 3/5!) (2, 9)-Adic Universal min(D)-Exclusion Cover
  Classes: 16416 structurally disjoint progressions (max mod 9 * 2^16 = 589824)
  Exact density: 178742 / 294912 = 89371/147456 (60.6086% > 3/5 of ALL odd Nat!)
  Verification: 100% PURE Lean 4.36.0 kernel `by decide` via bit-packed `AlthoferMod9`
                (ZERO `native_decide`, ZERO `sorry`, ZERO custom axioms).
-/

import AlthoferMod9
import AlthoferSixtyCoverPart0
import AlthoferSixtyCoverPart1
import AlthoferSixtyCoverPart2
import AlthoferSixtyCoverPart3
import AlthoferSixtyCoverPart4
import AlthoferSixtyCoverPart5
import AlthoferSixtyCoverPart6
import AlthoferSixtyCoverPart7
import AlthoferSixtyCoverPart8
import AlthoferSixtyCoverPart9
import AlthoferSixtyCoverPart10
import AlthoferSixtyCoverPart11
import AlthoferSixtyCoverPart12
import AlthoferSixtyCoverPart13
import AlthoferSixtyCoverPart14
import AlthoferSixtyCoverPart15
import AlthoferSixtyCoverPart16
import AlthoferSixtyCoverPart17
import AlthoferSixtyCoverPart18
import AlthoferSixtyCoverPart19
import AlthoferSixtyCoverPart20
import AlthoferSixtyCoverPart21
import AlthoferSixtyCoverPart22
import AlthoferSixtyCoverPart23
import AlthoferSixtyCoverPart24
import AlthoferSixtyCoverPart25
import AlthoferSixtyCoverPart26
import AlthoferSixtyCoverPart27
import AlthoferSixtyCoverPart28
import AlthoferSixtyCoverPart29
import AlthoferSixtyCoverPart30
import AlthoferSixtyCoverPart31
import AlthoferSixtyCoverPart32
import AlthoferSixtyCoverPart33
import AlthoferSixtyCoverPart34
import AlthoferSixtyCoverPart35
import AlthoferSixtyCoverPart36
import AlthoferSixtyCoverPart37
import AlthoferSixtyCoverPart38
import AlthoferSixtyCoverPart39
import AlthoferSixtyCoverPart40
import AlthoferSixtyCoverPart41
import AlthoferSixtyCoverPart42
import AlthoferSixtyCoverPart43
import AlthoferSixtyCoverPart44
import AlthoferSixtyCoverPart45
import AlthoferSixtyCoverPart46
import AlthoferSixtyCoverPart47
import AlthoferSixtyCoverPart48
import AlthoferSixtyCoverPart49
import AlthoferSixtyCoverPart50
import AlthoferSixtyCoverPart51
import AlthoferSixtyCoverPart52
import AlthoferSixtyCoverPart53
import AlthoferSixtyCoverPart54
import AlthoferSixtyCoverPart55
import AlthoferSixtyCoverPart56
import AlthoferSixtyCoverPart57
import AlthoferSixtyCoverPart58
import AlthoferSixtyCoverPart59
import AlthoferSixtyCoverPart60
import AlthoferSixtyCoverPart61
import AlthoferSixtyCoverPart62
import AlthoferSixtyCoverPart63
import AlthoferSixtyCoverPart64
import AlthoferSixtyCoverPart65
import AlthoferSixtyCoverPart66
import AlthoferSixtyCoverPart67
import AlthoferSixtyCoverPart68
import AlthoferSixtyCoverPart69
import AlthoferSixtyCoverPart70
import AlthoferSixtyCoverPart71

namespace AlthoferSixtyCover
open AlthoferGame AlthoferCert AlthoferFast AlthoferBackward AlthoferMod9

def cover1 : CoverTree := (.branch (.branch (.branch (.branch AlthoferSixtyCoverPart26.shard_1 AlthoferSixtyCoverPart27.shard_145) (.branch AlthoferSixtyCoverPart26.shard_73 AlthoferSixtyCoverPart26.shard_217)) (.branch (.branch AlthoferSixtyCoverPart26.shard_37 AlthoferSixtyCoverPart27.shard_181) (.branch AlthoferSixtyCoverPart27.shard_109 AlthoferSixtyCoverPart26.shard_253))) (.branch (.branch (.branch AlthoferSixtyCoverPart63.shard_19 AlthoferSixtyCoverPart49.shard_163) (.branch AlthoferSixtyCoverPart59.shard_91 AlthoferSixtyCoverPart13.shard_235)) (.branch (.branch AlthoferSixtyCoverPart29.shard_55 AlthoferSixtyCoverPart55.shard_199) (.branch AlthoferSixtyCoverPart38.shard_127 AlthoferSixtyCoverPart45.shard_271))))

theorem cover1_ok : checkCover9 1 1 cover1 = true := by
  simp [cover1, AlthoferSixtyCoverPart26.shard_1_ok, AlthoferSixtyCoverPart63.shard_19_ok, AlthoferSixtyCoverPart26.shard_37_ok, AlthoferSixtyCoverPart29.shard_55_ok, AlthoferSixtyCoverPart26.shard_73_ok, AlthoferSixtyCoverPart59.shard_91_ok, AlthoferSixtyCoverPart27.shard_109_ok, AlthoferSixtyCoverPart38.shard_127_ok, AlthoferSixtyCoverPart27.shard_145_ok, AlthoferSixtyCoverPart49.shard_163_ok, AlthoferSixtyCoverPart27.shard_181_ok, AlthoferSixtyCoverPart55.shard_199_ok, AlthoferSixtyCoverPart26.shard_217_ok, AlthoferSixtyCoverPart13.shard_235_ok, AlthoferSixtyCoverPart26.shard_253_ok, AlthoferSixtyCoverPart45.shard_271_ok]

theorem cover1_depth : checkDepth 16 1 cover1 = true := by
  simp [cover1, checkDepth, AlthoferSixtyCoverPart26.shard_1_depth, AlthoferSixtyCoverPart63.shard_19_depth, AlthoferSixtyCoverPart26.shard_37_depth, AlthoferSixtyCoverPart29.shard_55_depth, AlthoferSixtyCoverPart26.shard_73_depth, AlthoferSixtyCoverPart59.shard_91_depth, AlthoferSixtyCoverPart27.shard_109_depth, AlthoferSixtyCoverPart38.shard_127_depth, AlthoferSixtyCoverPart27.shard_145_depth, AlthoferSixtyCoverPart49.shard_163_depth, AlthoferSixtyCoverPart27.shard_181_depth, AlthoferSixtyCoverPart55.shard_199_depth, AlthoferSixtyCoverPart26.shard_217_depth, AlthoferSixtyCoverPart13.shard_235_depth, AlthoferSixtyCoverPart26.shard_253_depth, AlthoferSixtyCoverPart45.shard_271_depth]

theorem cover1_cnt : coverCount 16 1 cover1 = 26401 := by
  simp [cover1, coverCount, AlthoferSixtyCoverPart26.shard_1_cnt, AlthoferSixtyCoverPart63.shard_19_cnt, AlthoferSixtyCoverPart26.shard_37_cnt, AlthoferSixtyCoverPart29.shard_55_cnt, AlthoferSixtyCoverPart26.shard_73_cnt, AlthoferSixtyCoverPart59.shard_91_cnt, AlthoferSixtyCoverPart27.shard_109_cnt, AlthoferSixtyCoverPart38.shard_127_cnt, AlthoferSixtyCoverPart27.shard_145_cnt, AlthoferSixtyCoverPart49.shard_163_cnt, AlthoferSixtyCoverPart27.shard_181_cnt, AlthoferSixtyCoverPart55.shard_199_cnt, AlthoferSixtyCoverPart26.shard_217_cnt, AlthoferSixtyCoverPart13.shard_235_cnt, AlthoferSixtyCoverPart26.shard_253_cnt, AlthoferSixtyCoverPart45.shard_271_cnt]

def cover3 : CoverTree := (.branch (.branch (.branch (.branch AlthoferSixtyCoverPart44.shard_3 AlthoferSixtyCoverPart66.shard_147) (.branch AlthoferSixtyCoverPart24.shard_75 AlthoferSixtyCoverPart64.shard_219)) (.branch (.branch AlthoferSixtyCoverPart6.shard_39 AlthoferSixtyCoverPart26.shard_183) (.branch AlthoferSixtyCoverPart41.shard_111 AlthoferSixtyCoverPart27.shard_255))) (.branch (.branch (.branch AlthoferSixtyCoverPart20.shard_21 AlthoferSixtyCoverPart65.shard_165) (.branch AlthoferSixtyCoverPart48.shard_93 AlthoferSixtyCoverPart67.shard_237)) (.branch (.branch AlthoferSixtyCoverPart3.shard_57 AlthoferSixtyCoverPart27.shard_201) (.branch AlthoferSixtyCoverPart36.shard_129 AlthoferSixtyCoverPart37.shard_273))))

theorem cover3_ok : checkCover9 1 3 cover3 = true := by
  simp [cover3, AlthoferSixtyCoverPart44.shard_3_ok, AlthoferSixtyCoverPart20.shard_21_ok, AlthoferSixtyCoverPart6.shard_39_ok, AlthoferSixtyCoverPart3.shard_57_ok, AlthoferSixtyCoverPart24.shard_75_ok, AlthoferSixtyCoverPart48.shard_93_ok, AlthoferSixtyCoverPart41.shard_111_ok, AlthoferSixtyCoverPart36.shard_129_ok, AlthoferSixtyCoverPart66.shard_147_ok, AlthoferSixtyCoverPart65.shard_165_ok, AlthoferSixtyCoverPart26.shard_183_ok, AlthoferSixtyCoverPart27.shard_201_ok, AlthoferSixtyCoverPart64.shard_219_ok, AlthoferSixtyCoverPart67.shard_237_ok, AlthoferSixtyCoverPart27.shard_255_ok, AlthoferSixtyCoverPart37.shard_273_ok]

theorem cover3_depth : checkDepth 16 1 cover3 = true := by
  simp [cover3, checkDepth, AlthoferSixtyCoverPart44.shard_3_depth, AlthoferSixtyCoverPart20.shard_21_depth, AlthoferSixtyCoverPart6.shard_39_depth, AlthoferSixtyCoverPart3.shard_57_depth, AlthoferSixtyCoverPart24.shard_75_depth, AlthoferSixtyCoverPart48.shard_93_depth, AlthoferSixtyCoverPart41.shard_111_depth, AlthoferSixtyCoverPart36.shard_129_depth, AlthoferSixtyCoverPart66.shard_147_depth, AlthoferSixtyCoverPart65.shard_165_depth, AlthoferSixtyCoverPart26.shard_183_depth, AlthoferSixtyCoverPart27.shard_201_depth, AlthoferSixtyCoverPart64.shard_219_depth, AlthoferSixtyCoverPart67.shard_237_depth, AlthoferSixtyCoverPart27.shard_255_depth, AlthoferSixtyCoverPart37.shard_273_depth]

theorem cover3_cnt : coverCount 16 1 cover3 = 16718 := by
  simp [cover3, coverCount, AlthoferSixtyCoverPart44.shard_3_cnt, AlthoferSixtyCoverPart20.shard_21_cnt, AlthoferSixtyCoverPart6.shard_39_cnt, AlthoferSixtyCoverPart3.shard_57_cnt, AlthoferSixtyCoverPart24.shard_75_cnt, AlthoferSixtyCoverPart48.shard_93_cnt, AlthoferSixtyCoverPart41.shard_111_cnt, AlthoferSixtyCoverPart36.shard_129_cnt, AlthoferSixtyCoverPart66.shard_147_cnt, AlthoferSixtyCoverPart65.shard_165_cnt, AlthoferSixtyCoverPart26.shard_183_cnt, AlthoferSixtyCoverPart27.shard_201_cnt, AlthoferSixtyCoverPart64.shard_219_cnt, AlthoferSixtyCoverPart67.shard_237_cnt, AlthoferSixtyCoverPart27.shard_255_cnt, AlthoferSixtyCoverPart37.shard_273_cnt]

def cover5 : CoverTree := (.branch (.branch (.branch (.branch AlthoferSixtyCoverPart57.shard_5 AlthoferSixtyCoverPart8.shard_149) (.branch AlthoferSixtyCoverPart58.shard_77 AlthoferSixtyCoverPart50.shard_221)) (.branch (.branch AlthoferSixtyCoverPart28.shard_41 AlthoferSixtyCoverPart53.shard_185) (.branch AlthoferSixtyCoverPart46.shard_113 AlthoferSixtyCoverPart29.shard_257))) (.branch (.branch (.branch AlthoferSixtyCoverPart33.shard_23 AlthoferSixtyCoverPart16.shard_167) (.branch AlthoferSixtyCoverPart30.shard_95 AlthoferSixtyCoverPart38.shard_239)) (.branch (.branch AlthoferSixtyCoverPart60.shard_59 AlthoferSixtyCoverPart19.shard_203) (.branch AlthoferSixtyCoverPart42.shard_131 AlthoferSixtyCoverPart69.shard_275))))

theorem cover5_ok : checkCover9 1 5 cover5 = true := by
  simp [cover5, AlthoferSixtyCoverPart57.shard_5_ok, AlthoferSixtyCoverPart33.shard_23_ok, AlthoferSixtyCoverPart28.shard_41_ok, AlthoferSixtyCoverPart60.shard_59_ok, AlthoferSixtyCoverPart58.shard_77_ok, AlthoferSixtyCoverPart30.shard_95_ok, AlthoferSixtyCoverPart46.shard_113_ok, AlthoferSixtyCoverPart42.shard_131_ok, AlthoferSixtyCoverPart8.shard_149_ok, AlthoferSixtyCoverPart16.shard_167_ok, AlthoferSixtyCoverPart53.shard_185_ok, AlthoferSixtyCoverPart19.shard_203_ok, AlthoferSixtyCoverPart50.shard_221_ok, AlthoferSixtyCoverPart38.shard_239_ok, AlthoferSixtyCoverPart29.shard_257_ok, AlthoferSixtyCoverPart69.shard_275_ok]

theorem cover5_depth : checkDepth 16 1 cover5 = true := by
  simp [cover5, checkDepth, AlthoferSixtyCoverPart57.shard_5_depth, AlthoferSixtyCoverPart33.shard_23_depth, AlthoferSixtyCoverPart28.shard_41_depth, AlthoferSixtyCoverPart60.shard_59_depth, AlthoferSixtyCoverPart58.shard_77_depth, AlthoferSixtyCoverPart30.shard_95_depth, AlthoferSixtyCoverPart46.shard_113_depth, AlthoferSixtyCoverPart42.shard_131_depth, AlthoferSixtyCoverPart8.shard_149_depth, AlthoferSixtyCoverPart16.shard_167_depth, AlthoferSixtyCoverPart53.shard_185_depth, AlthoferSixtyCoverPart19.shard_203_depth, AlthoferSixtyCoverPart50.shard_221_depth, AlthoferSixtyCoverPart38.shard_239_depth, AlthoferSixtyCoverPart29.shard_257_depth, AlthoferSixtyCoverPart69.shard_275_depth]

theorem cover5_cnt : coverCount 16 1 cover5 = 19143 := by
  simp [cover5, coverCount, AlthoferSixtyCoverPart57.shard_5_cnt, AlthoferSixtyCoverPart33.shard_23_cnt, AlthoferSixtyCoverPart28.shard_41_cnt, AlthoferSixtyCoverPart60.shard_59_cnt, AlthoferSixtyCoverPart58.shard_77_cnt, AlthoferSixtyCoverPart30.shard_95_cnt, AlthoferSixtyCoverPart46.shard_113_cnt, AlthoferSixtyCoverPart42.shard_131_cnt, AlthoferSixtyCoverPart8.shard_149_cnt, AlthoferSixtyCoverPart16.shard_167_cnt, AlthoferSixtyCoverPart53.shard_185_cnt, AlthoferSixtyCoverPart19.shard_203_cnt, AlthoferSixtyCoverPart50.shard_221_cnt, AlthoferSixtyCoverPart38.shard_239_cnt, AlthoferSixtyCoverPart29.shard_257_cnt, AlthoferSixtyCoverPart69.shard_275_cnt]

def cover7 : CoverTree := (.branch (.branch (.branch (.branch AlthoferSixtyCoverPart56.shard_7 AlthoferSixtyCoverPart28.shard_151) (.branch AlthoferSixtyCoverPart42.shard_79 AlthoferSixtyCoverPart41.shard_223)) (.branch (.branch AlthoferSixtyCoverPart12.shard_43 AlthoferSixtyCoverPart58.shard_187) (.branch AlthoferSixtyCoverPart62.shard_115 AlthoferSixtyCoverPart51.shard_259))) (.branch (.branch (.branch AlthoferSixtyCoverPart15.shard_25 AlthoferSixtyCoverPart29.shard_169) (.branch AlthoferSixtyCoverPart31.shard_97 AlthoferSixtyCoverPart30.shard_241)) (.branch (.branch AlthoferSixtyCoverPart45.shard_61 AlthoferSixtyCoverPart71.shard_205) (.branch AlthoferSixtyCoverPart62.shard_133 AlthoferSixtyCoverPart1.shard_277))))

theorem cover7_ok : checkCover9 1 7 cover7 = true := by
  simp [cover7, AlthoferSixtyCoverPart56.shard_7_ok, AlthoferSixtyCoverPart15.shard_25_ok, AlthoferSixtyCoverPart12.shard_43_ok, AlthoferSixtyCoverPart45.shard_61_ok, AlthoferSixtyCoverPart42.shard_79_ok, AlthoferSixtyCoverPart31.shard_97_ok, AlthoferSixtyCoverPart62.shard_115_ok, AlthoferSixtyCoverPart62.shard_133_ok, AlthoferSixtyCoverPart28.shard_151_ok, AlthoferSixtyCoverPart29.shard_169_ok, AlthoferSixtyCoverPart58.shard_187_ok, AlthoferSixtyCoverPart71.shard_205_ok, AlthoferSixtyCoverPart41.shard_223_ok, AlthoferSixtyCoverPart30.shard_241_ok, AlthoferSixtyCoverPart51.shard_259_ok, AlthoferSixtyCoverPart1.shard_277_ok]

theorem cover7_depth : checkDepth 16 1 cover7 = true := by
  simp [cover7, checkDepth, AlthoferSixtyCoverPart56.shard_7_depth, AlthoferSixtyCoverPart15.shard_25_depth, AlthoferSixtyCoverPart12.shard_43_depth, AlthoferSixtyCoverPart45.shard_61_depth, AlthoferSixtyCoverPart42.shard_79_depth, AlthoferSixtyCoverPart31.shard_97_depth, AlthoferSixtyCoverPart62.shard_115_depth, AlthoferSixtyCoverPart62.shard_133_depth, AlthoferSixtyCoverPart28.shard_151_depth, AlthoferSixtyCoverPart29.shard_169_depth, AlthoferSixtyCoverPart58.shard_187_depth, AlthoferSixtyCoverPart71.shard_205_depth, AlthoferSixtyCoverPart41.shard_223_depth, AlthoferSixtyCoverPart30.shard_241_depth, AlthoferSixtyCoverPart51.shard_259_depth, AlthoferSixtyCoverPart1.shard_277_depth]

theorem cover7_cnt : coverCount 16 1 cover7 = 18750 := by
  simp [cover7, coverCount, AlthoferSixtyCoverPart56.shard_7_cnt, AlthoferSixtyCoverPart15.shard_25_cnt, AlthoferSixtyCoverPart12.shard_43_cnt, AlthoferSixtyCoverPart45.shard_61_cnt, AlthoferSixtyCoverPart42.shard_79_cnt, AlthoferSixtyCoverPart31.shard_97_cnt, AlthoferSixtyCoverPart62.shard_115_cnt, AlthoferSixtyCoverPart62.shard_133_cnt, AlthoferSixtyCoverPart28.shard_151_cnt, AlthoferSixtyCoverPart29.shard_169_cnt, AlthoferSixtyCoverPart58.shard_187_cnt, AlthoferSixtyCoverPart71.shard_205_cnt, AlthoferSixtyCoverPart41.shard_223_cnt, AlthoferSixtyCoverPart30.shard_241_cnt, AlthoferSixtyCoverPart51.shard_259_cnt, AlthoferSixtyCoverPart1.shard_277_cnt]

def cover9 : CoverTree := (.branch (.branch (.branch (.branch AlthoferSixtyCoverPart32.shard_9 AlthoferSixtyCoverPart2.shard_153) (.branch AlthoferSixtyCoverPart35.shard_81 AlthoferSixtyCoverPart35.shard_225)) (.branch (.branch AlthoferSixtyCoverPart70.shard_45 AlthoferSixtyCoverPart51.shard_189) (.branch AlthoferSixtyCoverPart21.shard_117 AlthoferSixtyCoverPart66.shard_261))) (.branch (.branch (.branch AlthoferSixtyCoverPart68.shard_27 AlthoferSixtyCoverPart25.shard_171) (.branch AlthoferSixtyCoverPart50.shard_99 AlthoferSixtyCoverPart70.shard_243)) (.branch (.branch AlthoferSixtyCoverPart34.shard_63 AlthoferSixtyCoverPart39.shard_207) (.branch AlthoferSixtyCoverPart5.shard_135 AlthoferSixtyCoverPart29.shard_279))))

theorem cover9_ok : checkCover9 1 9 cover9 = true := by
  simp [cover9, AlthoferSixtyCoverPart32.shard_9_ok, AlthoferSixtyCoverPart68.shard_27_ok, AlthoferSixtyCoverPart70.shard_45_ok, AlthoferSixtyCoverPart34.shard_63_ok, AlthoferSixtyCoverPart35.shard_81_ok, AlthoferSixtyCoverPart50.shard_99_ok, AlthoferSixtyCoverPart21.shard_117_ok, AlthoferSixtyCoverPart5.shard_135_ok, AlthoferSixtyCoverPart2.shard_153_ok, AlthoferSixtyCoverPart25.shard_171_ok, AlthoferSixtyCoverPart51.shard_189_ok, AlthoferSixtyCoverPart39.shard_207_ok, AlthoferSixtyCoverPart35.shard_225_ok, AlthoferSixtyCoverPart70.shard_243_ok, AlthoferSixtyCoverPart66.shard_261_ok, AlthoferSixtyCoverPart29.shard_279_ok]

theorem cover9_depth : checkDepth 16 1 cover9 = true := by
  simp [cover9, checkDepth, AlthoferSixtyCoverPart32.shard_9_depth, AlthoferSixtyCoverPart68.shard_27_depth, AlthoferSixtyCoverPart70.shard_45_depth, AlthoferSixtyCoverPart34.shard_63_depth, AlthoferSixtyCoverPart35.shard_81_depth, AlthoferSixtyCoverPart50.shard_99_depth, AlthoferSixtyCoverPart21.shard_117_depth, AlthoferSixtyCoverPart5.shard_135_depth, AlthoferSixtyCoverPart2.shard_153_depth, AlthoferSixtyCoverPart25.shard_171_depth, AlthoferSixtyCoverPart51.shard_189_depth, AlthoferSixtyCoverPart39.shard_207_depth, AlthoferSixtyCoverPart35.shard_225_depth, AlthoferSixtyCoverPart70.shard_243_depth, AlthoferSixtyCoverPart66.shard_261_depth, AlthoferSixtyCoverPart29.shard_279_depth]

theorem cover9_cnt : coverCount 16 1 cover9 = 16718 := by
  simp [cover9, coverCount, AlthoferSixtyCoverPart32.shard_9_cnt, AlthoferSixtyCoverPart68.shard_27_cnt, AlthoferSixtyCoverPart70.shard_45_cnt, AlthoferSixtyCoverPart34.shard_63_cnt, AlthoferSixtyCoverPart35.shard_81_cnt, AlthoferSixtyCoverPart50.shard_99_cnt, AlthoferSixtyCoverPart21.shard_117_cnt, AlthoferSixtyCoverPart5.shard_135_cnt, AlthoferSixtyCoverPart2.shard_153_cnt, AlthoferSixtyCoverPart25.shard_171_cnt, AlthoferSixtyCoverPart51.shard_189_cnt, AlthoferSixtyCoverPart39.shard_207_cnt, AlthoferSixtyCoverPart35.shard_225_cnt, AlthoferSixtyCoverPart70.shard_243_cnt, AlthoferSixtyCoverPart66.shard_261_cnt, AlthoferSixtyCoverPart29.shard_279_cnt]

def cover11 : CoverTree := (.branch (.branch (.branch (.branch AlthoferSixtyCoverPart0.shard_11 AlthoferSixtyCoverPart63.shard_155) (.branch AlthoferSixtyCoverPart71.shard_83 AlthoferSixtyCoverPart46.shard_227)) (.branch (.branch AlthoferSixtyCoverPart31.shard_47 AlthoferSixtyCoverPart32.shard_191) (.branch AlthoferSixtyCoverPart32.shard_119 AlthoferSixtyCoverPart17.shard_263))) (.branch (.branch (.branch AlthoferSixtyCoverPart54.shard_29 AlthoferSixtyCoverPart60.shard_173) (.branch AlthoferSixtyCoverPart56.shard_101 AlthoferSixtyCoverPart10.shard_245)) (.branch (.branch AlthoferSixtyCoverPart40.shard_65 AlthoferSixtyCoverPart43.shard_209) (.branch AlthoferSixtyCoverPart33.shard_137 AlthoferSixtyCoverPart54.shard_281))))

theorem cover11_ok : checkCover9 1 11 cover11 = true := by
  simp [cover11, AlthoferSixtyCoverPart0.shard_11_ok, AlthoferSixtyCoverPart54.shard_29_ok, AlthoferSixtyCoverPart31.shard_47_ok, AlthoferSixtyCoverPart40.shard_65_ok, AlthoferSixtyCoverPart71.shard_83_ok, AlthoferSixtyCoverPart56.shard_101_ok, AlthoferSixtyCoverPart32.shard_119_ok, AlthoferSixtyCoverPart33.shard_137_ok, AlthoferSixtyCoverPart63.shard_155_ok, AlthoferSixtyCoverPart60.shard_173_ok, AlthoferSixtyCoverPart32.shard_191_ok, AlthoferSixtyCoverPart43.shard_209_ok, AlthoferSixtyCoverPart46.shard_227_ok, AlthoferSixtyCoverPart10.shard_245_ok, AlthoferSixtyCoverPart17.shard_263_ok, AlthoferSixtyCoverPart54.shard_281_ok]

theorem cover11_depth : checkDepth 16 1 cover11 = true := by
  simp [cover11, checkDepth, AlthoferSixtyCoverPart0.shard_11_depth, AlthoferSixtyCoverPart54.shard_29_depth, AlthoferSixtyCoverPart31.shard_47_depth, AlthoferSixtyCoverPart40.shard_65_depth, AlthoferSixtyCoverPart71.shard_83_depth, AlthoferSixtyCoverPart56.shard_101_depth, AlthoferSixtyCoverPart32.shard_119_depth, AlthoferSixtyCoverPart33.shard_137_depth, AlthoferSixtyCoverPart63.shard_155_depth, AlthoferSixtyCoverPart60.shard_173_depth, AlthoferSixtyCoverPart32.shard_191_depth, AlthoferSixtyCoverPart43.shard_209_depth, AlthoferSixtyCoverPart46.shard_227_depth, AlthoferSixtyCoverPart10.shard_245_depth, AlthoferSixtyCoverPart17.shard_263_depth, AlthoferSixtyCoverPart54.shard_281_depth]

theorem cover11_cnt : coverCount 16 1 cover11 = 18750 := by
  simp [cover11, coverCount, AlthoferSixtyCoverPart0.shard_11_cnt, AlthoferSixtyCoverPart54.shard_29_cnt, AlthoferSixtyCoverPart31.shard_47_cnt, AlthoferSixtyCoverPart40.shard_65_cnt, AlthoferSixtyCoverPart71.shard_83_cnt, AlthoferSixtyCoverPart56.shard_101_cnt, AlthoferSixtyCoverPart32.shard_119_cnt, AlthoferSixtyCoverPart33.shard_137_cnt, AlthoferSixtyCoverPart63.shard_155_cnt, AlthoferSixtyCoverPart60.shard_173_cnt, AlthoferSixtyCoverPart32.shard_191_cnt, AlthoferSixtyCoverPart43.shard_209_cnt, AlthoferSixtyCoverPart46.shard_227_cnt, AlthoferSixtyCoverPart10.shard_245_cnt, AlthoferSixtyCoverPart17.shard_263_cnt, AlthoferSixtyCoverPart54.shard_281_cnt]

def cover13 : CoverTree := (.branch (.branch (.branch (.branch AlthoferSixtyCoverPart68.shard_13 AlthoferSixtyCoverPart43.shard_157) (.branch AlthoferSixtyCoverPart18.shard_85 AlthoferSixtyCoverPart61.shard_229)) (.branch (.branch AlthoferSixtyCoverPart34.shard_49 AlthoferSixtyCoverPart33.shard_193) (.branch AlthoferSixtyCoverPart14.shard_121 AlthoferSixtyCoverPart28.shard_265))) (.branch (.branch (.branch AlthoferSixtyCoverPart28.shard_31 AlthoferSixtyCoverPart47.shard_175) (.branch AlthoferSixtyCoverPart57.shard_103 AlthoferSixtyCoverPart33.shard_247)) (.branch (.branch AlthoferSixtyCoverPart52.shard_67 AlthoferSixtyCoverPart59.shard_211) (.branch AlthoferSixtyCoverPart11.shard_139 AlthoferSixtyCoverPart55.shard_283))))

theorem cover13_ok : checkCover9 1 13 cover13 = true := by
  simp [cover13, AlthoferSixtyCoverPart68.shard_13_ok, AlthoferSixtyCoverPart28.shard_31_ok, AlthoferSixtyCoverPart34.shard_49_ok, AlthoferSixtyCoverPart52.shard_67_ok, AlthoferSixtyCoverPart18.shard_85_ok, AlthoferSixtyCoverPart57.shard_103_ok, AlthoferSixtyCoverPart14.shard_121_ok, AlthoferSixtyCoverPart11.shard_139_ok, AlthoferSixtyCoverPart43.shard_157_ok, AlthoferSixtyCoverPart47.shard_175_ok, AlthoferSixtyCoverPart33.shard_193_ok, AlthoferSixtyCoverPart59.shard_211_ok, AlthoferSixtyCoverPart61.shard_229_ok, AlthoferSixtyCoverPart33.shard_247_ok, AlthoferSixtyCoverPart28.shard_265_ok, AlthoferSixtyCoverPart55.shard_283_ok]

theorem cover13_depth : checkDepth 16 1 cover13 = true := by
  simp [cover13, checkDepth, AlthoferSixtyCoverPart68.shard_13_depth, AlthoferSixtyCoverPart28.shard_31_depth, AlthoferSixtyCoverPart34.shard_49_depth, AlthoferSixtyCoverPart52.shard_67_depth, AlthoferSixtyCoverPart18.shard_85_depth, AlthoferSixtyCoverPart57.shard_103_depth, AlthoferSixtyCoverPart14.shard_121_depth, AlthoferSixtyCoverPart11.shard_139_depth, AlthoferSixtyCoverPart43.shard_157_depth, AlthoferSixtyCoverPart47.shard_175_depth, AlthoferSixtyCoverPart33.shard_193_depth, AlthoferSixtyCoverPart59.shard_211_depth, AlthoferSixtyCoverPart61.shard_229_depth, AlthoferSixtyCoverPart33.shard_247_depth, AlthoferSixtyCoverPart28.shard_265_depth, AlthoferSixtyCoverPart55.shard_283_depth]

theorem cover13_cnt : coverCount 16 1 cover13 = 19143 := by
  simp [cover13, coverCount, AlthoferSixtyCoverPart68.shard_13_cnt, AlthoferSixtyCoverPart28.shard_31_cnt, AlthoferSixtyCoverPart34.shard_49_cnt, AlthoferSixtyCoverPart52.shard_67_cnt, AlthoferSixtyCoverPart18.shard_85_cnt, AlthoferSixtyCoverPart57.shard_103_cnt, AlthoferSixtyCoverPart14.shard_121_cnt, AlthoferSixtyCoverPart11.shard_139_cnt, AlthoferSixtyCoverPart43.shard_157_cnt, AlthoferSixtyCoverPart47.shard_175_cnt, AlthoferSixtyCoverPart33.shard_193_cnt, AlthoferSixtyCoverPart59.shard_211_cnt, AlthoferSixtyCoverPart61.shard_229_cnt, AlthoferSixtyCoverPart33.shard_247_cnt, AlthoferSixtyCoverPart28.shard_265_cnt, AlthoferSixtyCoverPart55.shard_283_cnt]

def cover15 : CoverTree := (.branch (.branch (.branch (.branch AlthoferSixtyCoverPart40.shard_15 AlthoferSixtyCoverPart37.shard_159) (.branch AlthoferSixtyCoverPart26.shard_87 AlthoferSixtyCoverPart7.shard_231)) (.branch (.branch AlthoferSixtyCoverPart64.shard_51 AlthoferSixtyCoverPart49.shard_195) (.branch AlthoferSixtyCoverPart69.shard_123 AlthoferSixtyCoverPart23.shard_267))) (.branch (.branch (.branch AlthoferSixtyCoverPart26.shard_33 AlthoferSixtyCoverPart36.shard_177) (.branch AlthoferSixtyCoverPart27.shard_105 AlthoferSixtyCoverPart4.shard_249)) (.branch (.branch AlthoferSixtyCoverPart67.shard_69 AlthoferSixtyCoverPart22.shard_213) (.branch AlthoferSixtyCoverPart65.shard_141 AlthoferSixtyCoverPart47.shard_285))))

theorem cover15_ok : checkCover9 1 15 cover15 = true := by
  simp [cover15, AlthoferSixtyCoverPart40.shard_15_ok, AlthoferSixtyCoverPart26.shard_33_ok, AlthoferSixtyCoverPart64.shard_51_ok, AlthoferSixtyCoverPart67.shard_69_ok, AlthoferSixtyCoverPart26.shard_87_ok, AlthoferSixtyCoverPart27.shard_105_ok, AlthoferSixtyCoverPart69.shard_123_ok, AlthoferSixtyCoverPart65.shard_141_ok, AlthoferSixtyCoverPart37.shard_159_ok, AlthoferSixtyCoverPart36.shard_177_ok, AlthoferSixtyCoverPart49.shard_195_ok, AlthoferSixtyCoverPart22.shard_213_ok, AlthoferSixtyCoverPart7.shard_231_ok, AlthoferSixtyCoverPart4.shard_249_ok, AlthoferSixtyCoverPart23.shard_267_ok, AlthoferSixtyCoverPart47.shard_285_ok]

theorem cover15_depth : checkDepth 16 1 cover15 = true := by
  simp [cover15, checkDepth, AlthoferSixtyCoverPart40.shard_15_depth, AlthoferSixtyCoverPart26.shard_33_depth, AlthoferSixtyCoverPart64.shard_51_depth, AlthoferSixtyCoverPart67.shard_69_depth, AlthoferSixtyCoverPart26.shard_87_depth, AlthoferSixtyCoverPart27.shard_105_depth, AlthoferSixtyCoverPart69.shard_123_depth, AlthoferSixtyCoverPart65.shard_141_depth, AlthoferSixtyCoverPart37.shard_159_depth, AlthoferSixtyCoverPart36.shard_177_depth, AlthoferSixtyCoverPart49.shard_195_depth, AlthoferSixtyCoverPart22.shard_213_depth, AlthoferSixtyCoverPart7.shard_231_depth, AlthoferSixtyCoverPart4.shard_249_depth, AlthoferSixtyCoverPart23.shard_267_depth, AlthoferSixtyCoverPart47.shard_285_depth]

theorem cover15_cnt : coverCount 16 1 cover15 = 16718 := by
  simp [cover15, coverCount, AlthoferSixtyCoverPart40.shard_15_cnt, AlthoferSixtyCoverPart26.shard_33_cnt, AlthoferSixtyCoverPart64.shard_51_cnt, AlthoferSixtyCoverPart67.shard_69_cnt, AlthoferSixtyCoverPart26.shard_87_cnt, AlthoferSixtyCoverPart27.shard_105_cnt, AlthoferSixtyCoverPart69.shard_123_cnt, AlthoferSixtyCoverPart65.shard_141_cnt, AlthoferSixtyCoverPart37.shard_159_cnt, AlthoferSixtyCoverPart36.shard_177_cnt, AlthoferSixtyCoverPart49.shard_195_cnt, AlthoferSixtyCoverPart22.shard_213_cnt, AlthoferSixtyCoverPart7.shard_231_cnt, AlthoferSixtyCoverPart4.shard_249_cnt, AlthoferSixtyCoverPart23.shard_267_cnt, AlthoferSixtyCoverPart47.shard_285_cnt]

def cover17 : CoverTree := (.branch (.branch (.branch (.branch AlthoferSixtyCoverPart44.shard_17 AlthoferSixtyCoverPart39.shard_161) (.branch AlthoferSixtyCoverPart52.shard_89 AlthoferSixtyCoverPart32.shard_233)) (.branch (.branch AlthoferSixtyCoverPart9.shard_53 AlthoferSixtyCoverPart53.shard_197) (.branch AlthoferSixtyCoverPart48.shard_125 AlthoferSixtyCoverPart61.shard_269))) (.branch (.branch (.branch AlthoferSixtyCoverPart27.shard_35 AlthoferSixtyCoverPart26.shard_179) (.branch AlthoferSixtyCoverPart26.shard_107 AlthoferSixtyCoverPart27.shard_251)) (.branch (.branch AlthoferSixtyCoverPart27.shard_71 AlthoferSixtyCoverPart27.shard_215) (.branch AlthoferSixtyCoverPart26.shard_143 AlthoferSixtyCoverPart27.shard_287))))

theorem cover17_ok : checkCover9 1 17 cover17 = true := by
  simp [cover17, AlthoferSixtyCoverPart44.shard_17_ok, AlthoferSixtyCoverPart27.shard_35_ok, AlthoferSixtyCoverPart9.shard_53_ok, AlthoferSixtyCoverPart27.shard_71_ok, AlthoferSixtyCoverPart52.shard_89_ok, AlthoferSixtyCoverPart26.shard_107_ok, AlthoferSixtyCoverPart48.shard_125_ok, AlthoferSixtyCoverPart26.shard_143_ok, AlthoferSixtyCoverPart39.shard_161_ok, AlthoferSixtyCoverPart26.shard_179_ok, AlthoferSixtyCoverPart53.shard_197_ok, AlthoferSixtyCoverPart27.shard_215_ok, AlthoferSixtyCoverPart32.shard_233_ok, AlthoferSixtyCoverPart27.shard_251_ok, AlthoferSixtyCoverPart61.shard_269_ok, AlthoferSixtyCoverPart27.shard_287_ok]

theorem cover17_depth : checkDepth 16 1 cover17 = true := by
  simp [cover17, checkDepth, AlthoferSixtyCoverPart44.shard_17_depth, AlthoferSixtyCoverPart27.shard_35_depth, AlthoferSixtyCoverPart9.shard_53_depth, AlthoferSixtyCoverPart27.shard_71_depth, AlthoferSixtyCoverPart52.shard_89_depth, AlthoferSixtyCoverPart26.shard_107_depth, AlthoferSixtyCoverPart48.shard_125_depth, AlthoferSixtyCoverPart26.shard_143_depth, AlthoferSixtyCoverPart39.shard_161_depth, AlthoferSixtyCoverPart26.shard_179_depth, AlthoferSixtyCoverPart53.shard_197_depth, AlthoferSixtyCoverPart27.shard_215_depth, AlthoferSixtyCoverPart32.shard_233_depth, AlthoferSixtyCoverPart27.shard_251_depth, AlthoferSixtyCoverPart61.shard_269_depth, AlthoferSixtyCoverPart27.shard_287_depth]

theorem cover17_cnt : coverCount 16 1 cover17 = 26401 := by
  simp [cover17, coverCount, AlthoferSixtyCoverPart44.shard_17_cnt, AlthoferSixtyCoverPart27.shard_35_cnt, AlthoferSixtyCoverPart9.shard_53_cnt, AlthoferSixtyCoverPart27.shard_71_cnt, AlthoferSixtyCoverPart52.shard_89_cnt, AlthoferSixtyCoverPart26.shard_107_cnt, AlthoferSixtyCoverPart48.shard_125_cnt, AlthoferSixtyCoverPart26.shard_143_cnt, AlthoferSixtyCoverPart39.shard_161_cnt, AlthoferSixtyCoverPart26.shard_179_cnt, AlthoferSixtyCoverPart53.shard_197_cnt, AlthoferSixtyCoverPart27.shard_215_cnt, AlthoferSixtyCoverPart32.shard_233_cnt, AlthoferSixtyCoverPart27.shard_251_cnt, AlthoferSixtyCoverPart61.shard_269_cnt, AlthoferSixtyCoverPart27.shard_287_cnt]

theorem exact_excluded_odd_count : countOddMod18 16 cover1 cover3 cover5 cover7 cover9 cover11 cover13 cover15 cover17 = 178742 := by
  rw [countOddMod18_eq 16 cover1 cover3 cover5 cover7 cover9 cover11 cover13 cover15 cover17 cover1_depth cover3_depth cover5_depth cover7_depth cover9_depth cover11_depth cover13_depth cover15_depth cover17_depth,
      cover1_cnt, cover3_cnt, cover5_cnt, cover7_cnt, cover9_cnt, cover11_cnt, cover13_cnt, cover15_cnt, cover17_cnt]

theorem strictly_over_three_fifths :
    5 * countOddMod18 16 cover1 cover3 cover5 cover7 cover9 cover11 cover13 cover15 cover17 > 27 * 2 ^ (16 - 1) := by
  rw [exact_excluded_odd_count]; decide

theorem not_minD_of_inCoverMod18_sixty (M : AlthoferModel) (n : Nat)
    (hn : n ≥ 9 * 2 ^ 17)
    (hin : inCoverMod18 cover1 cover3 cover5 cover7 cover9 cover11 cover13 cover15 cover17 n = true) : ¬ isMinD M n :=
  not_minD_of_inCoverMod18 16 cover1 cover3 cover5 cover7 cover9 cover11 cover13 cover15 cover17
    cover1_ok cover1_depth cover3_ok cover3_depth cover5_ok cover5_depth cover7_ok cover7_depth cover9_ok cover9_depth cover11_ok cover11_depth cover13_ok cover13_depth cover15_ok cover15_depth cover17_ok cover17_depth M n hn hin

end AlthoferSixtyCover

#print axioms AlthoferSixtyCover.exact_excluded_odd_count
#print axioms AlthoferSixtyCover.strictly_over_three_fifths
#print axioms AlthoferSixtyCover.not_minD_of_inCoverMod18_sixty
