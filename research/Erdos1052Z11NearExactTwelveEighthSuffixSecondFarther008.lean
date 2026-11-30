import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head96 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨96, by decide +kernel⟩

private theorem head_checked96 : eighthHeadCheck 57541523968855453 40509232342592651263 head96 = true := by
  decide +kernel

private def head97 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨97, by decide +kernel⟩

private theorem head_97_part_0 :
    (((eighthFourthChoices 57541523968855453 40509232342592651263 head97).drop 0).take 4).all (eighthFourthCheck 57541523968855453 40509232342592651263 head97) = true := by
  decide +kernel

private theorem head_97_part_1 :
    (((eighthFourthChoices 57541523968855453 40509232342592651263 head97).drop 4).take 4).all (eighthFourthCheck 57541523968855453 40509232342592651263 head97) = true := by
  decide +kernel

private theorem head_97_part_2 :
    (((eighthFourthChoices 57541523968855453 40509232342592651263 head97).drop 8).take 4).all (eighthFourthCheck 57541523968855453 40509232342592651263 head97) = true := by
  decide +kernel

private theorem head_checked97 : eighthHeadCheck 57541523968855453 40509232342592651263 head97 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head97).drop 0).all (eighthFourthCheck 57541523968855453 40509232342592651263 head97) = true
  refine all_of_verified_fourth_slice head_97_part_0 ?_
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head97).drop 4).all (eighthFourthCheck 57541523968855453 40509232342592651263 head97) = true
  refine all_of_verified_fourth_slice head_97_part_1 ?_
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head97).drop 8).all (eighthFourthCheck 57541523968855453 40509232342592651263 head97) = true
  refine all_of_verified_fourth_slice head_97_part_2 ?_
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head97).drop 12).all (eighthFourthCheck 57541523968855453 40509232342592651263 head97) = true
  decide +kernel

private def head98 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨98, by decide +kernel⟩

private theorem head_checked98 : eighthHeadCheck 57541523968855453 40509232342592651263 head98 = true := by
  decide +kernel

private def head99 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨99, by decide +kernel⟩

private theorem head_checked99 : eighthHeadCheck 57541523968855453 40509232342592651263 head99 = true := by
  decide +kernel

private def head100 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨100, by decide +kernel⟩

private theorem head_checked100 : eighthHeadCheck 57541523968855453 40509232342592651263 head100 = true := by
  decide +kernel

private def head101 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨101, by decide +kernel⟩

private theorem head_checked101 : eighthHeadCheck 57541523968855453 40509232342592651263 head101 = true := by
  decide +kernel

private def head102 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨102, by decide +kernel⟩

private theorem head_checked102 : eighthHeadCheck 57541523968855453 40509232342592651263 head102 = true := by
  decide +kernel

private def head103 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨103, by decide +kernel⟩

private theorem head_checked103 : eighthHeadCheck 57541523968855453 40509232342592651263 head103 = true := by
  decide +kernel

private def head104 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨104, by decide +kernel⟩

private theorem head_checked104 : eighthHeadCheck 57541523968855453 40509232342592651263 head104 = true := by
  decide +kernel

private def head105 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨105, by decide +kernel⟩

private theorem head_checked105 : eighthHeadCheck 57541523968855453 40509232342592651263 head105 = true := by
  decide +kernel

private def head106 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨106, by decide +kernel⟩

private theorem head_checked106 : eighthHeadCheck 57541523968855453 40509232342592651263 head106 = true := by
  decide +kernel

theorem secondFarther_suffix_slice_008 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 96).take 11).all (eighthHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked96
  · exact head_checked97
  · exact head_checked98
  · exact head_checked99
  · exact head_checked100
  · exact head_checked101
  · exact head_checked102
  · exact head_checked103
  · exact head_checked104
  · exact head_checked105
  · exact head_checked106

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
