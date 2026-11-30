import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head119 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨119, by decide +kernel⟩

private theorem head_119_part_0 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head119).drop 0).take 6).all (eighthFourthCheck 57541523965341613 40509232342592651263 head119) = true := by
  decide +kernel

private theorem head_119_part_1 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head119).drop 6).take 6).all (eighthFourthCheck 57541523965341613 40509232342592651263 head119) = true := by
  decide +kernel

private theorem head_119_part_2 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head119).drop 12).take 3).all (eighthFourthCheck 57541523965341613 40509232342592651263 head119) = true := by
  decide +kernel

private theorem head_checked119 : eighthHeadCheck 57541523965341613 40509232342592651263 head119 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head119).drop 0).all (eighthFourthCheck 57541523965341613 40509232342592651263 head119) = true
  refine all_of_verified_fourth_slice head_119_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head119).drop 6).all (eighthFourthCheck 57541523965341613 40509232342592651263 head119) = true
  refine all_of_verified_fourth_slice head_119_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head119).drop 12).all (eighthFourthCheck 57541523965341613 40509232342592651263 head119) = true
  refine all_of_verified_fourth_slice head_119_part_2 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head119).drop 15).all (eighthFourthCheck 57541523965341613 40509232342592651263 head119) = true
  decide +kernel

private def head120 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨120, by decide +kernel⟩

private theorem head_120_part_0 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head120).drop 0).take 4).all (eighthFourthCheck 57541523965341613 40509232342592651263 head120) = true := by
  decide +kernel

private theorem head_120_part_1 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head120).drop 4).take 3).all (eighthFourthCheck 57541523965341613 40509232342592651263 head120) = true := by
  decide +kernel

private theorem head_120_part_2 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head120).drop 7).take 6).all (eighthFourthCheck 57541523965341613 40509232342592651263 head120) = true := by
  decide +kernel

private theorem head_checked120 : eighthHeadCheck 57541523965341613 40509232342592651263 head120 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head120).drop 0).all (eighthFourthCheck 57541523965341613 40509232342592651263 head120) = true
  refine all_of_verified_fourth_slice head_120_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head120).drop 4).all (eighthFourthCheck 57541523965341613 40509232342592651263 head120) = true
  refine all_of_verified_fourth_slice head_120_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head120).drop 7).all (eighthFourthCheck 57541523965341613 40509232342592651263 head120) = true
  refine all_of_verified_fourth_slice head_120_part_2 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head120).drop 13).all (eighthFourthCheck 57541523965341613 40509232342592651263 head120) = true
  decide +kernel

private def head121 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨121, by decide +kernel⟩

private theorem head_checked121 : eighthHeadCheck 57541523965341613 40509232342592651263 head121 = true := by
  decide +kernel

private def head122 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨122, by decide +kernel⟩

private theorem head_checked122 : eighthHeadCheck 57541523965341613 40509232342592651263 head122 = true := by
  decide +kernel

theorem firstFarther_suffix_slice_013 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 119).take 4).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked119
  · exact head_checked120
  · exact head_checked121
  · exact head_checked122

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
