import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head33 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨33, by decide +kernel⟩

private theorem head_checked33 : eighthHeadCheck 57541523968855453 25364273089539473407 head33 = true := by
  decide +kernel

private def head34 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨34, by decide +kernel⟩

private theorem head_34_part_0 :
    (((eighthFourthChoices 57541523968855453 25364273089539473407 head34).drop 0).take 4).all (eighthFourthCheck 57541523968855453 25364273089539473407 head34) = true := by
  decide +kernel

private theorem head_34_part_1 :
    (((eighthFourthChoices 57541523968855453 25364273089539473407 head34).drop 4).take 8).all (eighthFourthCheck 57541523968855453 25364273089539473407 head34) = true := by
  decide +kernel

private theorem head_checked34 : eighthHeadCheck 57541523968855453 25364273089539473407 head34 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523968855453 25364273089539473407 head34).drop 0).all (eighthFourthCheck 57541523968855453 25364273089539473407 head34) = true
  refine all_of_verified_fourth_slice head_34_part_0 ?_
  change ((eighthFourthChoices 57541523968855453 25364273089539473407 head34).drop 4).all (eighthFourthCheck 57541523968855453 25364273089539473407 head34) = true
  refine all_of_verified_fourth_slice head_34_part_1 ?_
  change ((eighthFourthChoices 57541523968855453 25364273089539473407 head34).drop 12).all (eighthFourthCheck 57541523968855453 25364273089539473407 head34) = true
  decide +kernel

private def head35 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨35, by decide +kernel⟩

private theorem head_35_part_0 :
    (((eighthFourthChoices 57541523968855453 25364273089539473407 head35).drop 0).take 5).all (eighthFourthCheck 57541523968855453 25364273089539473407 head35) = true := by
  decide +kernel

private theorem head_35_part_1 :
    (((eighthFourthChoices 57541523968855453 25364273089539473407 head35).drop 5).take 8).all (eighthFourthCheck 57541523968855453 25364273089539473407 head35) = true := by
  decide +kernel

private theorem head_checked35 : eighthHeadCheck 57541523968855453 25364273089539473407 head35 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523968855453 25364273089539473407 head35).drop 0).all (eighthFourthCheck 57541523968855453 25364273089539473407 head35) = true
  refine all_of_verified_fourth_slice head_35_part_0 ?_
  change ((eighthFourthChoices 57541523968855453 25364273089539473407 head35).drop 5).all (eighthFourthCheck 57541523968855453 25364273089539473407 head35) = true
  refine all_of_verified_fourth_slice head_35_part_1 ?_
  change ((eighthFourthChoices 57541523968855453 25364273089539473407 head35).drop 13).all (eighthFourthCheck 57541523968855453 25364273089539473407 head35) = true
  decide +kernel

private def head36 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨36, by decide +kernel⟩

private theorem head_checked36 : eighthHeadCheck 57541523968855453 25364273089539473407 head36 = true := by
  decide +kernel

private def head37 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨37, by decide +kernel⟩

private theorem head_checked37 : eighthHeadCheck 57541523968855453 25364273089539473407 head37 = true := by
  decide +kernel

private def head38 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨38, by decide +kernel⟩

private theorem head_checked38 : eighthHeadCheck 57541523968855453 25364273089539473407 head38 = true := by
  decide +kernel

private def head39 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨39, by decide +kernel⟩

private theorem head_checked39 : eighthHeadCheck 57541523968855453 25364273089539473407 head39 = true := by
  decide +kernel

private def head40 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨40, by decide +kernel⟩

private theorem head_checked40 : eighthHeadCheck 57541523968855453 25364273089539473407 head40 = true := by
  decide +kernel

private def head41 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨41, by decide +kernel⟩

private theorem head_checked41 : eighthHeadCheck 57541523968855453 25364273089539473407 head41 = true := by
  decide +kernel

theorem secondNear_suffix_slice_003 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 33).take 9).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked33
  · exact head_checked34
  · exact head_checked35
  · exact head_checked36
  · exact head_checked37
  · exact head_checked38
  · exact head_checked39
  · exact head_checked40
  · exact head_checked41

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
