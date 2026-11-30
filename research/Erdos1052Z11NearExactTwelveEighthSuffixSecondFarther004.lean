import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head56 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨56, by decide +kernel⟩

private theorem head_checked56 : eighthHeadCheck 57541523968855453 40509232342592651263 head56 = true := by
  decide +kernel

private def head57 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨57, by decide +kernel⟩

private theorem head_checked57 : eighthHeadCheck 57541523968855453 40509232342592651263 head57 = true := by
  decide +kernel

private def head58 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨58, by decide +kernel⟩

private theorem head_checked58 : eighthHeadCheck 57541523968855453 40509232342592651263 head58 = true := by
  decide +kernel

private def head59 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨59, by decide +kernel⟩

private theorem head_checked59 : eighthHeadCheck 57541523968855453 40509232342592651263 head59 = true := by
  decide +kernel

private def head60 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨60, by decide +kernel⟩

private theorem head_checked60 : eighthHeadCheck 57541523968855453 40509232342592651263 head60 = true := by
  decide +kernel

private def head61 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨61, by decide +kernel⟩

private theorem head_checked61 : eighthHeadCheck 57541523968855453 40509232342592651263 head61 = true := by
  decide +kernel

private def head62 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨62, by decide +kernel⟩

private theorem head_checked62 : eighthHeadCheck 57541523968855453 40509232342592651263 head62 = true := by
  decide +kernel

private def head63 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨63, by decide +kernel⟩

private theorem head_checked63 : eighthHeadCheck 57541523968855453 40509232342592651263 head63 = true := by
  decide +kernel

private def head64 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨64, by decide +kernel⟩

private theorem head_checked64 : eighthHeadCheck 57541523968855453 40509232342592651263 head64 = true := by
  decide +kernel

private def head65 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨65, by decide +kernel⟩

private theorem head_65_part_0 :
    (((eighthFourthChoices 57541523968855453 40509232342592651263 head65).drop 0).take 4).all (eighthFourthCheck 57541523968855453 40509232342592651263 head65) = true := by
  decide +kernel

private theorem head_65_part_1 :
    (((eighthFourthChoices 57541523968855453 40509232342592651263 head65).drop 4).take 8).all (eighthFourthCheck 57541523968855453 40509232342592651263 head65) = true := by
  decide +kernel

private theorem head_checked65 : eighthHeadCheck 57541523968855453 40509232342592651263 head65 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head65).drop 0).all (eighthFourthCheck 57541523968855453 40509232342592651263 head65) = true
  refine all_of_verified_fourth_slice head_65_part_0 ?_
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head65).drop 4).all (eighthFourthCheck 57541523968855453 40509232342592651263 head65) = true
  refine all_of_verified_fourth_slice head_65_part_1 ?_
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head65).drop 12).all (eighthFourthCheck 57541523968855453 40509232342592651263 head65) = true
  decide +kernel

private def head66 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨66, by decide +kernel⟩

private theorem head_66_part_0 :
    (((eighthFourthChoices 57541523968855453 40509232342592651263 head66).drop 0).take 5).all (eighthFourthCheck 57541523968855453 40509232342592651263 head66) = true := by
  decide +kernel

private theorem head_66_part_1 :
    (((eighthFourthChoices 57541523968855453 40509232342592651263 head66).drop 5).take 5).all (eighthFourthCheck 57541523968855453 40509232342592651263 head66) = true := by
  decide +kernel

private theorem head_checked66 : eighthHeadCheck 57541523968855453 40509232342592651263 head66 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head66).drop 0).all (eighthFourthCheck 57541523968855453 40509232342592651263 head66) = true
  refine all_of_verified_fourth_slice head_66_part_0 ?_
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head66).drop 5).all (eighthFourthCheck 57541523968855453 40509232342592651263 head66) = true
  refine all_of_verified_fourth_slice head_66_part_1 ?_
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head66).drop 10).all (eighthFourthCheck 57541523968855453 40509232342592651263 head66) = true
  decide +kernel

theorem secondFarther_suffix_slice_004 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 56).take 11).all (eighthHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked56
  · exact head_checked57
  · exact head_checked58
  · exact head_checked59
  · exact head_checked60
  · exact head_checked61
  · exact head_checked62
  · exact head_checked63
  · exact head_checked64
  · exact head_checked65
  · exact head_checked66

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
