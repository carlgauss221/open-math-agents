import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head97 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨97, by decide +kernel⟩

private theorem head_97_part_0 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head97).drop 0).take 3).all (eighthFourthCheck 57541523965341613 40509232342592651263 head97) = true := by
  decide +kernel

private theorem head_97_part_1 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head97).drop 3).take 4).all (eighthFourthCheck 57541523965341613 40509232342592651263 head97) = true := by
  decide +kernel

private theorem head_97_part_2 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head97).drop 7).take 8).all (eighthFourthCheck 57541523965341613 40509232342592651263 head97) = true := by
  decide +kernel

private theorem head_checked97 : eighthHeadCheck 57541523965341613 40509232342592651263 head97 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head97).drop 0).all (eighthFourthCheck 57541523965341613 40509232342592651263 head97) = true
  refine all_of_verified_fourth_slice head_97_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head97).drop 3).all (eighthFourthCheck 57541523965341613 40509232342592651263 head97) = true
  refine all_of_verified_fourth_slice head_97_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head97).drop 7).all (eighthFourthCheck 57541523965341613 40509232342592651263 head97) = true
  refine all_of_verified_fourth_slice head_97_part_2 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head97).drop 15).all (eighthFourthCheck 57541523965341613 40509232342592651263 head97) = true
  decide +kernel

private def head98 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨98, by decide +kernel⟩

private theorem head_98_part_0 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head98).drop 0).take 3).all (eighthFourthCheck 57541523965341613 40509232342592651263 head98) = true := by
  decide +kernel

private theorem head_98_part_1 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head98).drop 3).take 4).all (eighthFourthCheck 57541523965341613 40509232342592651263 head98) = true := by
  decide +kernel

private theorem head_98_part_2 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head98).drop 7).take 7).all (eighthFourthCheck 57541523965341613 40509232342592651263 head98) = true := by
  decide +kernel

private theorem head_checked98 : eighthHeadCheck 57541523965341613 40509232342592651263 head98 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head98).drop 0).all (eighthFourthCheck 57541523965341613 40509232342592651263 head98) = true
  refine all_of_verified_fourth_slice head_98_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head98).drop 3).all (eighthFourthCheck 57541523965341613 40509232342592651263 head98) = true
  refine all_of_verified_fourth_slice head_98_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head98).drop 7).all (eighthFourthCheck 57541523965341613 40509232342592651263 head98) = true
  refine all_of_verified_fourth_slice head_98_part_2 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head98).drop 14).all (eighthFourthCheck 57541523965341613 40509232342592651263 head98) = true
  decide +kernel

private def head99 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨99, by decide +kernel⟩

private theorem head_99_part_0 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head99).drop 0).take 4).all (eighthFourthCheck 57541523965341613 40509232342592651263 head99) = true := by
  decide +kernel

private theorem head_99_part_1 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head99).drop 4).take 8).all (eighthFourthCheck 57541523965341613 40509232342592651263 head99) = true := by
  decide +kernel

private theorem head_99_part_2 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head99).drop 12).take 3).all (eighthFourthCheck 57541523965341613 40509232342592651263 head99) = true := by
  decide +kernel

private theorem head_checked99 : eighthHeadCheck 57541523965341613 40509232342592651263 head99 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head99).drop 0).all (eighthFourthCheck 57541523965341613 40509232342592651263 head99) = true
  refine all_of_verified_fourth_slice head_99_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head99).drop 4).all (eighthFourthCheck 57541523965341613 40509232342592651263 head99) = true
  refine all_of_verified_fourth_slice head_99_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head99).drop 12).all (eighthFourthCheck 57541523965341613 40509232342592651263 head99) = true
  refine all_of_verified_fourth_slice head_99_part_2 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head99).drop 15).all (eighthFourthCheck 57541523965341613 40509232342592651263 head99) = true
  decide +kernel

theorem firstFarther_suffix_slice_010 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 97).take 3).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked97
  · exact head_checked98
  · exact head_checked99

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
