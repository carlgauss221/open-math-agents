import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head67 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨67, by decide +kernel⟩

private theorem head_67_part_0 :
    (((eighthFourthChoices 57541523968855453 40509232342592651263 head67).drop 0).take 4).all (eighthFourthCheck 57541523968855453 40509232342592651263 head67) = true := by
  decide +kernel

private theorem head_67_part_1 :
    (((eighthFourthChoices 57541523968855453 40509232342592651263 head67).drop 4).take 6).all (eighthFourthCheck 57541523968855453 40509232342592651263 head67) = true := by
  decide +kernel

private theorem head_checked67 : eighthHeadCheck 57541523968855453 40509232342592651263 head67 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head67).drop 0).all (eighthFourthCheck 57541523968855453 40509232342592651263 head67) = true
  refine all_of_verified_fourth_slice head_67_part_0 ?_
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head67).drop 4).all (eighthFourthCheck 57541523968855453 40509232342592651263 head67) = true
  refine all_of_verified_fourth_slice head_67_part_1 ?_
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head67).drop 10).all (eighthFourthCheck 57541523968855453 40509232342592651263 head67) = true
  decide +kernel

private def head68 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨68, by decide +kernel⟩

private theorem head_checked68 : eighthHeadCheck 57541523968855453 40509232342592651263 head68 = true := by
  decide +kernel

private def head69 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨69, by decide +kernel⟩

private theorem head_checked69 : eighthHeadCheck 57541523968855453 40509232342592651263 head69 = true := by
  decide +kernel

private def head70 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨70, by decide +kernel⟩

private theorem head_70_part_0 :
    (((eighthFourthChoices 57541523968855453 40509232342592651263 head70).drop 0).take 5).all (eighthFourthCheck 57541523968855453 40509232342592651263 head70) = true := by
  decide +kernel

private theorem head_70_part_1 :
    (((eighthFourthChoices 57541523968855453 40509232342592651263 head70).drop 5).take 6).all (eighthFourthCheck 57541523968855453 40509232342592651263 head70) = true := by
  decide +kernel

private theorem head_checked70 : eighthHeadCheck 57541523968855453 40509232342592651263 head70 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head70).drop 0).all (eighthFourthCheck 57541523968855453 40509232342592651263 head70) = true
  refine all_of_verified_fourth_slice head_70_part_0 ?_
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head70).drop 5).all (eighthFourthCheck 57541523968855453 40509232342592651263 head70) = true
  refine all_of_verified_fourth_slice head_70_part_1 ?_
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head70).drop 11).all (eighthFourthCheck 57541523968855453 40509232342592651263 head70) = true
  decide +kernel

private def head71 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨71, by decide +kernel⟩

private theorem head_checked71 : eighthHeadCheck 57541523968855453 40509232342592651263 head71 = true := by
  decide +kernel

private def head72 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨72, by decide +kernel⟩

private theorem head_checked72 : eighthHeadCheck 57541523968855453 40509232342592651263 head72 = true := by
  decide +kernel

private def head73 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨73, by decide +kernel⟩

private theorem head_checked73 : eighthHeadCheck 57541523968855453 40509232342592651263 head73 = true := by
  decide +kernel

private def head74 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨74, by decide +kernel⟩

private theorem head_checked74 : eighthHeadCheck 57541523968855453 40509232342592651263 head74 = true := by
  decide +kernel

theorem secondFarther_suffix_slice_005 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 67).take 8).all (eighthHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked67
  · exact head_checked68
  · exact head_checked69
  · exact head_checked70
  · exact head_checked71
  · exact head_checked72
  · exact head_checked73
  · exact head_checked74

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
