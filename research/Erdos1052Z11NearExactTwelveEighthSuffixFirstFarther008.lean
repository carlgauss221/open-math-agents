import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head85 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨85, by decide +kernel⟩

private theorem head_85_part_0 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head85).drop 0).take 4).all (eighthFourthCheck 57541523965341613 40509232342592651263 head85) = true := by
  decide +kernel

private theorem head_85_part_1 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head85).drop 4).take 8).all (eighthFourthCheck 57541523965341613 40509232342592651263 head85) = true := by
  decide +kernel

private theorem head_checked85 : eighthHeadCheck 57541523965341613 40509232342592651263 head85 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head85).drop 0).all (eighthFourthCheck 57541523965341613 40509232342592651263 head85) = true
  refine all_of_verified_fourth_slice head_85_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head85).drop 4).all (eighthFourthCheck 57541523965341613 40509232342592651263 head85) = true
  refine all_of_verified_fourth_slice head_85_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head85).drop 12).all (eighthFourthCheck 57541523965341613 40509232342592651263 head85) = true
  decide +kernel

private def head86 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨86, by decide +kernel⟩

private theorem head_86_part_0 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head86).drop 0).take 5).all (eighthFourthCheck 57541523965341613 40509232342592651263 head86) = true := by
  decide +kernel

private theorem head_86_part_1 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head86).drop 5).take 6).all (eighthFourthCheck 57541523965341613 40509232342592651263 head86) = true := by
  decide +kernel

private theorem head_checked86 : eighthHeadCheck 57541523965341613 40509232342592651263 head86 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head86).drop 0).all (eighthFourthCheck 57541523965341613 40509232342592651263 head86) = true
  refine all_of_verified_fourth_slice head_86_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head86).drop 5).all (eighthFourthCheck 57541523965341613 40509232342592651263 head86) = true
  refine all_of_verified_fourth_slice head_86_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head86).drop 11).all (eighthFourthCheck 57541523965341613 40509232342592651263 head86) = true
  decide +kernel

private def head87 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨87, by decide +kernel⟩

private theorem head_87_part_0 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head87).drop 0).take 4).all (eighthFourthCheck 57541523965341613 40509232342592651263 head87) = true := by
  decide +kernel

private theorem head_87_part_1 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head87).drop 4).take 6).all (eighthFourthCheck 57541523965341613 40509232342592651263 head87) = true := by
  decide +kernel

private theorem head_87_part_2 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head87).drop 10).take 1).all (eighthFourthCheck 57541523965341613 40509232342592651263 head87) = true := by
  decide +kernel

private theorem head_checked87 : eighthHeadCheck 57541523965341613 40509232342592651263 head87 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head87).drop 0).all (eighthFourthCheck 57541523965341613 40509232342592651263 head87) = true
  refine all_of_verified_fourth_slice head_87_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head87).drop 4).all (eighthFourthCheck 57541523965341613 40509232342592651263 head87) = true
  refine all_of_verified_fourth_slice head_87_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head87).drop 10).all (eighthFourthCheck 57541523965341613 40509232342592651263 head87) = true
  refine all_of_verified_fourth_slice head_87_part_2 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head87).drop 11).all (eighthFourthCheck 57541523965341613 40509232342592651263 head87) = true
  decide +kernel

private def head88 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨88, by decide +kernel⟩

private theorem head_checked88 : eighthHeadCheck 57541523965341613 40509232342592651263 head88 = true := by
  decide +kernel

theorem firstFarther_suffix_slice_008 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 85).take 4).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked85
  · exact head_checked86
  · exact head_checked87
  · exact head_checked88

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
