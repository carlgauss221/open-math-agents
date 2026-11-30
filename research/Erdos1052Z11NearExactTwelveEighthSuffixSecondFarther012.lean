import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head140 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨140, by decide +kernel⟩

private theorem head_140_part_0 :
    (((eighthFourthChoices 57541523968855453 40509232342592651263 head140).drop 0).take 6).all (eighthFourthCheck 57541523968855453 40509232342592651263 head140) = true := by
  decide +kernel

private theorem head_140_part_1 :
    (((eighthFourthChoices 57541523968855453 40509232342592651263 head140).drop 6).take 6).all (eighthFourthCheck 57541523968855453 40509232342592651263 head140) = true := by
  decide +kernel

private theorem head_checked140 : eighthHeadCheck 57541523968855453 40509232342592651263 head140 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head140).drop 0).all (eighthFourthCheck 57541523968855453 40509232342592651263 head140) = true
  refine all_of_verified_fourth_slice head_140_part_0 ?_
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head140).drop 6).all (eighthFourthCheck 57541523968855453 40509232342592651263 head140) = true
  refine all_of_verified_fourth_slice head_140_part_1 ?_
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head140).drop 12).all (eighthFourthCheck 57541523968855453 40509232342592651263 head140) = true
  decide +kernel

private def head141 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨141, by decide +kernel⟩

private theorem head_141_part_0 :
    (((eighthFourthChoices 57541523968855453 40509232342592651263 head141).drop 0).take 5).all (eighthFourthCheck 57541523968855453 40509232342592651263 head141) = true := by
  decide +kernel

private theorem head_141_part_1 :
    (((eighthFourthChoices 57541523968855453 40509232342592651263 head141).drop 5).take 6).all (eighthFourthCheck 57541523968855453 40509232342592651263 head141) = true := by
  decide +kernel

private theorem head_checked141 : eighthHeadCheck 57541523968855453 40509232342592651263 head141 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head141).drop 0).all (eighthFourthCheck 57541523968855453 40509232342592651263 head141) = true
  refine all_of_verified_fourth_slice head_141_part_0 ?_
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head141).drop 5).all (eighthFourthCheck 57541523968855453 40509232342592651263 head141) = true
  refine all_of_verified_fourth_slice head_141_part_1 ?_
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head141).drop 11).all (eighthFourthCheck 57541523968855453 40509232342592651263 head141) = true
  decide +kernel

private def head142 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨142, by decide +kernel⟩

private theorem head_142_part_0 :
    (((eighthFourthChoices 57541523968855453 40509232342592651263 head142).drop 0).take 4).all (eighthFourthCheck 57541523968855453 40509232342592651263 head142) = true := by
  decide +kernel

private theorem head_142_part_1 :
    (((eighthFourthChoices 57541523968855453 40509232342592651263 head142).drop 4).take 5).all (eighthFourthCheck 57541523968855453 40509232342592651263 head142) = true := by
  decide +kernel

private theorem head_checked142 : eighthHeadCheck 57541523968855453 40509232342592651263 head142 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head142).drop 0).all (eighthFourthCheck 57541523968855453 40509232342592651263 head142) = true
  refine all_of_verified_fourth_slice head_142_part_0 ?_
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head142).drop 4).all (eighthFourthCheck 57541523968855453 40509232342592651263 head142) = true
  refine all_of_verified_fourth_slice head_142_part_1 ?_
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head142).drop 9).all (eighthFourthCheck 57541523968855453 40509232342592651263 head142) = true
  decide +kernel

private def head143 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨143, by decide +kernel⟩

private theorem head_checked143 : eighthHeadCheck 57541523968855453 40509232342592651263 head143 = true := by
  decide +kernel

private def head144 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨144, by decide +kernel⟩

private theorem head_checked144 : eighthHeadCheck 57541523968855453 40509232342592651263 head144 = true := by
  decide +kernel

private def head145 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨145, by decide +kernel⟩

private theorem head_checked145 : eighthHeadCheck 57541523968855453 40509232342592651263 head145 = true := by
  decide +kernel

private def head146 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨146, by decide +kernel⟩

private theorem head_checked146 : eighthHeadCheck 57541523968855453 40509232342592651263 head146 = true := by
  decide +kernel

theorem secondFarther_suffix_slice_012 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 140).take 7).all (eighthHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked140
  · exact head_checked141
  · exact head_checked142
  · exact head_checked143
  · exact head_checked144
  · exact head_checked145
  · exact head_checked146

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
