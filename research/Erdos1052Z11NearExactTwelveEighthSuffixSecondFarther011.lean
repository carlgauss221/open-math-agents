import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head132 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨132, by decide +kernel⟩

private theorem head_132_part_0 :
    (((eighthFourthChoices 57541523968855453 40509232342592651263 head132).drop 0).take 4).all (eighthFourthCheck 57541523968855453 40509232342592651263 head132) = true := by
  decide +kernel

private theorem head_132_part_1 :
    (((eighthFourthChoices 57541523968855453 40509232342592651263 head132).drop 4).take 9).all (eighthFourthCheck 57541523968855453 40509232342592651263 head132) = true := by
  decide +kernel

private theorem head_checked132 : eighthHeadCheck 57541523968855453 40509232342592651263 head132 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head132).drop 0).all (eighthFourthCheck 57541523968855453 40509232342592651263 head132) = true
  refine all_of_verified_fourth_slice head_132_part_0 ?_
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head132).drop 4).all (eighthFourthCheck 57541523968855453 40509232342592651263 head132) = true
  refine all_of_verified_fourth_slice head_132_part_1 ?_
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head132).drop 13).all (eighthFourthCheck 57541523968855453 40509232342592651263 head132) = true
  decide +kernel

private def head133 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨133, by decide +kernel⟩

private theorem head_checked133 : eighthHeadCheck 57541523968855453 40509232342592651263 head133 = true := by
  decide +kernel

private def head134 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨134, by decide +kernel⟩

private theorem head_checked134 : eighthHeadCheck 57541523968855453 40509232342592651263 head134 = true := by
  decide +kernel

private def head135 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨135, by decide +kernel⟩

private theorem head_checked135 : eighthHeadCheck 57541523968855453 40509232342592651263 head135 = true := by
  decide +kernel

private def head136 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨136, by decide +kernel⟩

private theorem head_checked136 : eighthHeadCheck 57541523968855453 40509232342592651263 head136 = true := by
  decide +kernel

private def head137 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨137, by decide +kernel⟩

private theorem head_checked137 : eighthHeadCheck 57541523968855453 40509232342592651263 head137 = true := by
  decide +kernel

private def head138 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨138, by decide +kernel⟩

private theorem head_checked138 : eighthHeadCheck 57541523968855453 40509232342592651263 head138 = true := by
  decide +kernel

private def head139 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨139, by decide +kernel⟩

private theorem head_139_part_0 :
    (((eighthFourthChoices 57541523968855453 40509232342592651263 head139).drop 0).take 5).all (eighthFourthCheck 57541523968855453 40509232342592651263 head139) = true := by
  decide +kernel

private theorem head_139_part_1 :
    (((eighthFourthChoices 57541523968855453 40509232342592651263 head139).drop 5).take 9).all (eighthFourthCheck 57541523968855453 40509232342592651263 head139) = true := by
  decide +kernel

private theorem head_checked139 : eighthHeadCheck 57541523968855453 40509232342592651263 head139 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head139).drop 0).all (eighthFourthCheck 57541523968855453 40509232342592651263 head139) = true
  refine all_of_verified_fourth_slice head_139_part_0 ?_
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head139).drop 5).all (eighthFourthCheck 57541523968855453 40509232342592651263 head139) = true
  refine all_of_verified_fourth_slice head_139_part_1 ?_
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head139).drop 14).all (eighthFourthCheck 57541523968855453 40509232342592651263 head139) = true
  decide +kernel

theorem secondFarther_suffix_slice_011 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 132).take 8).all (eighthHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked132
  · exact head_checked133
  · exact head_checked134
  · exact head_checked135
  · exact head_checked136
  · exact head_checked137
  · exact head_checked138
  · exact head_checked139

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
