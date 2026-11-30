import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head188 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨188, by decide +kernel⟩

private theorem head_checked188 : eighthHeadCheck 57541523965341613 40509232342592651263 head188 = true := by
  decide +kernel

private def head189 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨189, by decide +kernel⟩

private theorem head_checked189 : eighthHeadCheck 57541523965341613 40509232342592651263 head189 = true := by
  decide +kernel

private def head190 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨190, by decide +kernel⟩

private theorem head_checked190 : eighthHeadCheck 57541523965341613 40509232342592651263 head190 = true := by
  decide +kernel

private def head191 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨191, by decide +kernel⟩

private theorem head_checked191 : eighthHeadCheck 57541523965341613 40509232342592651263 head191 = true := by
  decide +kernel

private def head192 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨192, by decide +kernel⟩

private theorem head_checked192 : eighthHeadCheck 57541523965341613 40509232342592651263 head192 = true := by
  decide +kernel

private def head193 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨193, by decide +kernel⟩

private theorem head_193_part_0 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head193).drop 0).take 4).all (eighthFourthCheck 57541523965341613 40509232342592651263 head193) = true := by
  decide +kernel

private theorem head_193_part_1 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head193).drop 4).take 5).all (eighthFourthCheck 57541523965341613 40509232342592651263 head193) = true := by
  decide +kernel

private theorem head_193_part_2 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head193).drop 9).take 3).all (eighthFourthCheck 57541523965341613 40509232342592651263 head193) = true := by
  decide +kernel

private theorem head_checked193 : eighthHeadCheck 57541523965341613 40509232342592651263 head193 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head193).drop 0).all (eighthFourthCheck 57541523965341613 40509232342592651263 head193) = true
  refine all_of_verified_fourth_slice head_193_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head193).drop 4).all (eighthFourthCheck 57541523965341613 40509232342592651263 head193) = true
  refine all_of_verified_fourth_slice head_193_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head193).drop 9).all (eighthFourthCheck 57541523965341613 40509232342592651263 head193) = true
  refine all_of_verified_fourth_slice head_193_part_2 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head193).drop 12).all (eighthFourthCheck 57541523965341613 40509232342592651263 head193) = true
  decide +kernel

private def head194 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨194, by decide +kernel⟩

private theorem head_checked194 : eighthHeadCheck 57541523965341613 40509232342592651263 head194 = true := by
  decide +kernel

private def head195 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨195, by decide +kernel⟩

private theorem head_checked195 : eighthHeadCheck 57541523965341613 40509232342592651263 head195 = true := by
  decide +kernel

theorem firstFarther_suffix_slice_021 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 188).take 8).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked188
  · exact head_checked189
  · exact head_checked190
  · exact head_checked191
  · exact head_checked192
  · exact head_checked193
  · exact head_checked194
  · exact head_checked195

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
