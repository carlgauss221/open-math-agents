import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head100 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨100, by decide +kernel⟩

private theorem head_100_part_0 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head100).drop 0).take 5).all (eighthFourthCheck 57541523965341613 40509232342592651263 head100) = true := by
  decide +kernel

private theorem head_100_part_1 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head100).drop 5).take 9).all (eighthFourthCheck 57541523965341613 40509232342592651263 head100) = true := by
  decide +kernel

private theorem head_checked100 : eighthHeadCheck 57541523965341613 40509232342592651263 head100 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head100).drop 0).all (eighthFourthCheck 57541523965341613 40509232342592651263 head100) = true
  refine all_of_verified_fourth_slice head_100_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head100).drop 5).all (eighthFourthCheck 57541523965341613 40509232342592651263 head100) = true
  refine all_of_verified_fourth_slice head_100_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head100).drop 14).all (eighthFourthCheck 57541523965341613 40509232342592651263 head100) = true
  decide +kernel

private def head101 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨101, by decide +kernel⟩

private theorem head_101_part_0 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head101).drop 0).take 3).all (eighthFourthCheck 57541523965341613 40509232342592651263 head101) = true := by
  decide +kernel

private theorem head_101_part_1 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head101).drop 3).take 8).all (eighthFourthCheck 57541523965341613 40509232342592651263 head101) = true := by
  decide +kernel

private theorem head_checked101 : eighthHeadCheck 57541523965341613 40509232342592651263 head101 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head101).drop 0).all (eighthFourthCheck 57541523965341613 40509232342592651263 head101) = true
  refine all_of_verified_fourth_slice head_101_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head101).drop 3).all (eighthFourthCheck 57541523965341613 40509232342592651263 head101) = true
  refine all_of_verified_fourth_slice head_101_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head101).drop 11).all (eighthFourthCheck 57541523965341613 40509232342592651263 head101) = true
  decide +kernel

private def head102 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨102, by decide +kernel⟩

private theorem head_checked102 : eighthHeadCheck 57541523965341613 40509232342592651263 head102 = true := by
  decide +kernel

private def head103 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨103, by decide +kernel⟩

private theorem head_checked103 : eighthHeadCheck 57541523965341613 40509232342592651263 head103 = true := by
  decide +kernel

private def head104 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨104, by decide +kernel⟩

private theorem head_checked104 : eighthHeadCheck 57541523965341613 40509232342592651263 head104 = true := by
  decide +kernel

private def head105 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨105, by decide +kernel⟩

private theorem head_checked105 : eighthHeadCheck 57541523965341613 40509232342592651263 head105 = true := by
  decide +kernel

private def head106 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨106, by decide +kernel⟩

private theorem head_checked106 : eighthHeadCheck 57541523965341613 40509232342592651263 head106 = true := by
  decide +kernel

private def head107 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨107, by decide +kernel⟩

private theorem head_checked107 : eighthHeadCheck 57541523965341613 40509232342592651263 head107 = true := by
  decide +kernel

theorem firstFarther_suffix_slice_011 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 100).take 8).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked100
  · exact head_checked101
  · exact head_checked102
  · exact head_checked103
  · exact head_checked104
  · exact head_checked105
  · exact head_checked106
  · exact head_checked107

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
