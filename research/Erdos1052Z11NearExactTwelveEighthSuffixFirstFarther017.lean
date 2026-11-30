import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head166 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨166, by decide +kernel⟩

private theorem head_checked166 : eighthHeadCheck 57541523965341613 40509232342592651263 head166 = true := by
  decide +kernel

private def head167 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨167, by decide +kernel⟩

private theorem head_checked167 : eighthHeadCheck 57541523965341613 40509232342592651263 head167 = true := by
  decide +kernel

private def head168 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨168, by decide +kernel⟩

private theorem head_checked168 : eighthHeadCheck 57541523965341613 40509232342592651263 head168 = true := by
  decide +kernel

private def head169 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨169, by decide +kernel⟩

private theorem head_checked169 : eighthHeadCheck 57541523965341613 40509232342592651263 head169 = true := by
  decide +kernel

private def head170 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨170, by decide +kernel⟩

private theorem head_checked170 : eighthHeadCheck 57541523965341613 40509232342592651263 head170 = true := by
  decide +kernel

private def head171 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨171, by decide +kernel⟩

private theorem head_checked171 : eighthHeadCheck 57541523965341613 40509232342592651263 head171 = true := by
  decide +kernel

private def head172 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨172, by decide +kernel⟩

private theorem head_172_part_0 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head172).drop 0).take 4).all (eighthFourthCheck 57541523965341613 40509232342592651263 head172) = true := by
  decide +kernel

private theorem head_172_part_1 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head172).drop 4).take 6).all (eighthFourthCheck 57541523965341613 40509232342592651263 head172) = true := by
  decide +kernel

private theorem head_172_part_2 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head172).drop 10).take 3).all (eighthFourthCheck 57541523965341613 40509232342592651263 head172) = true := by
  decide +kernel

private theorem head_checked172 : eighthHeadCheck 57541523965341613 40509232342592651263 head172 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head172).drop 0).all (eighthFourthCheck 57541523965341613 40509232342592651263 head172) = true
  refine all_of_verified_fourth_slice head_172_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head172).drop 4).all (eighthFourthCheck 57541523965341613 40509232342592651263 head172) = true
  refine all_of_verified_fourth_slice head_172_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head172).drop 10).all (eighthFourthCheck 57541523965341613 40509232342592651263 head172) = true
  refine all_of_verified_fourth_slice head_172_part_2 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head172).drop 13).all (eighthFourthCheck 57541523965341613 40509232342592651263 head172) = true
  decide +kernel

private def head173 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨173, by decide +kernel⟩

private theorem head_checked173 : eighthHeadCheck 57541523965341613 40509232342592651263 head173 = true := by
  decide +kernel

theorem firstFarther_suffix_slice_017 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 166).take 8).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked166
  · exact head_checked167
  · exact head_checked168
  · exact head_checked169
  · exact head_checked170
  · exact head_checked171
  · exact head_checked172
  · exact head_checked173

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
