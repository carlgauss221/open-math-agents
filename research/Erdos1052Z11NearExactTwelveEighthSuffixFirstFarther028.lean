import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head259 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨259, by decide +kernel⟩

private theorem head_checked259 : eighthHeadCheck 57541523965341613 40509232342592651263 head259 = true := by
  decide +kernel

private def head260 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨260, by decide +kernel⟩

private theorem head_checked260 : eighthHeadCheck 57541523965341613 40509232342592651263 head260 = true := by
  decide +kernel

private def head261 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨261, by decide +kernel⟩

private theorem head_checked261 : eighthHeadCheck 57541523965341613 40509232342592651263 head261 = true := by
  decide +kernel

private def head262 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨262, by decide +kernel⟩

private theorem head_checked262 : eighthHeadCheck 57541523965341613 40509232342592651263 head262 = true := by
  decide +kernel

private def head263 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨263, by decide +kernel⟩

private theorem head_checked263 : eighthHeadCheck 57541523965341613 40509232342592651263 head263 = true := by
  decide +kernel

private def head264 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨264, by decide +kernel⟩

private theorem head_264_part_0 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head264).drop 0).take 5).all (eighthFourthCheck 57541523965341613 40509232342592651263 head264) = true := by
  decide +kernel

private theorem head_264_part_1 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head264).drop 5).take 6).all (eighthFourthCheck 57541523965341613 40509232342592651263 head264) = true := by
  decide +kernel

private theorem head_checked264 : eighthHeadCheck 57541523965341613 40509232342592651263 head264 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head264).drop 0).all (eighthFourthCheck 57541523965341613 40509232342592651263 head264) = true
  refine all_of_verified_fourth_slice head_264_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head264).drop 5).all (eighthFourthCheck 57541523965341613 40509232342592651263 head264) = true
  refine all_of_verified_fourth_slice head_264_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head264).drop 11).all (eighthFourthCheck 57541523965341613 40509232342592651263 head264) = true
  decide +kernel

private def head265 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨265, by decide +kernel⟩

private theorem head_265_part_0 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head265).drop 0).take 2).all (eighthFourthCheck 57541523965341613 40509232342592651263 head265) = true := by
  decide +kernel

private theorem head_265_part_1 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head265).drop 2).take 7).all (eighthFourthCheck 57541523965341613 40509232342592651263 head265) = true := by
  decide +kernel

private theorem head_checked265 : eighthHeadCheck 57541523965341613 40509232342592651263 head265 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head265).drop 0).all (eighthFourthCheck 57541523965341613 40509232342592651263 head265) = true
  refine all_of_verified_fourth_slice head_265_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head265).drop 2).all (eighthFourthCheck 57541523965341613 40509232342592651263 head265) = true
  refine all_of_verified_fourth_slice head_265_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head265).drop 9).all (eighthFourthCheck 57541523965341613 40509232342592651263 head265) = true
  decide +kernel

private def head266 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨266, by decide +kernel⟩

private theorem head_checked266 : eighthHeadCheck 57541523965341613 40509232342592651263 head266 = true := by
  decide +kernel

private def head267 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨267, by decide +kernel⟩

private theorem head_checked267 : eighthHeadCheck 57541523965341613 40509232342592651263 head267 = true := by
  decide +kernel

private def head268 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨268, by decide +kernel⟩

private theorem head_checked268 : eighthHeadCheck 57541523965341613 40509232342592651263 head268 = true := by
  decide +kernel

private def head269 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨269, by decide +kernel⟩

private theorem head_checked269 : eighthHeadCheck 57541523965341613 40509232342592651263 head269 = true := by
  decide +kernel

theorem firstFarther_suffix_slice_028 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 259).take 11).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked259
  · exact head_checked260
  · exact head_checked261
  · exact head_checked262
  · exact head_checked263
  · exact head_checked264
  · exact head_checked265
  · exact head_checked266
  · exact head_checked267
  · exact head_checked268
  · exact head_checked269

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
