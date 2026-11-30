import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head178 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨178, by decide +kernel⟩

private theorem head_checked178 : eighthHeadCheck 57541523965341613 40509232342592651263 head178 = true := by
  decide +kernel

private def head179 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨179, by decide +kernel⟩

private theorem head_checked179 : eighthHeadCheck 57541523965341613 40509232342592651263 head179 = true := by
  decide +kernel

private def head180 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨180, by decide +kernel⟩

private theorem head_checked180 : eighthHeadCheck 57541523965341613 40509232342592651263 head180 = true := by
  decide +kernel

private def head181 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨181, by decide +kernel⟩

private theorem head_checked181 : eighthHeadCheck 57541523965341613 40509232342592651263 head181 = true := by
  decide +kernel

private def head182 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨182, by decide +kernel⟩

private theorem head_checked182 : eighthHeadCheck 57541523965341613 40509232342592651263 head182 = true := by
  decide +kernel

private def head183 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨183, by decide +kernel⟩

private theorem head_checked183 : eighthHeadCheck 57541523965341613 40509232342592651263 head183 = true := by
  decide +kernel

private def head184 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨184, by decide +kernel⟩

private theorem head_184_part_0 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head184).drop 0).take 4).all (eighthFourthCheck 57541523965341613 40509232342592651263 head184) = true := by
  decide +kernel

private theorem head_184_part_1 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head184).drop 4).take 5).all (eighthFourthCheck 57541523965341613 40509232342592651263 head184) = true := by
  decide +kernel

private theorem head_184_part_2 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head184).drop 9).take 5).all (eighthFourthCheck 57541523965341613 40509232342592651263 head184) = true := by
  decide +kernel

private theorem head_checked184 : eighthHeadCheck 57541523965341613 40509232342592651263 head184 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head184).drop 0).all (eighthFourthCheck 57541523965341613 40509232342592651263 head184) = true
  refine all_of_verified_fourth_slice head_184_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head184).drop 4).all (eighthFourthCheck 57541523965341613 40509232342592651263 head184) = true
  refine all_of_verified_fourth_slice head_184_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head184).drop 9).all (eighthFourthCheck 57541523965341613 40509232342592651263 head184) = true
  refine all_of_verified_fourth_slice head_184_part_2 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head184).drop 14).all (eighthFourthCheck 57541523965341613 40509232342592651263 head184) = true
  decide +kernel

theorem firstFarther_suffix_slice_019 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 178).take 7).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked178
  · exact head_checked179
  · exact head_checked180
  · exact head_checked181
  · exact head_checked182
  · exact head_checked183
  · exact head_checked184

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
