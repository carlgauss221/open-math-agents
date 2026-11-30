import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head95 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨95, by decide +kernel⟩

private theorem head_95_part_0 :
    (((eighthFourthChoices 57541523968855453 25364273089539473407 head95).drop 0).take 5).all (eighthFourthCheck 57541523968855453 25364273089539473407 head95) = true := by
  decide +kernel

private theorem head_95_part_1 :
    (((eighthFourthChoices 57541523968855453 25364273089539473407 head95).drop 5).take 7).all (eighthFourthCheck 57541523968855453 25364273089539473407 head95) = true := by
  decide +kernel

private theorem head_checked95 : eighthHeadCheck 57541523968855453 25364273089539473407 head95 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523968855453 25364273089539473407 head95).drop 0).all (eighthFourthCheck 57541523968855453 25364273089539473407 head95) = true
  refine all_of_verified_fourth_slice head_95_part_0 ?_
  change ((eighthFourthChoices 57541523968855453 25364273089539473407 head95).drop 5).all (eighthFourthCheck 57541523968855453 25364273089539473407 head95) = true
  refine all_of_verified_fourth_slice head_95_part_1 ?_
  change ((eighthFourthChoices 57541523968855453 25364273089539473407 head95).drop 12).all (eighthFourthCheck 57541523968855453 25364273089539473407 head95) = true
  decide +kernel

private def head96 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨96, by decide +kernel⟩

private theorem head_checked96 : eighthHeadCheck 57541523968855453 25364273089539473407 head96 = true := by
  decide +kernel

private def head97 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨97, by decide +kernel⟩

private theorem head_checked97 : eighthHeadCheck 57541523968855453 25364273089539473407 head97 = true := by
  decide +kernel

private def head98 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨98, by decide +kernel⟩

private theorem head_checked98 : eighthHeadCheck 57541523968855453 25364273089539473407 head98 = true := by
  decide +kernel

private def head99 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨99, by decide +kernel⟩

private theorem head_checked99 : eighthHeadCheck 57541523968855453 25364273089539473407 head99 = true := by
  decide +kernel

private def head100 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨100, by decide +kernel⟩

private theorem head_checked100 : eighthHeadCheck 57541523968855453 25364273089539473407 head100 = true := by
  decide +kernel

theorem secondNear_suffix_slice_009 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 95).take 6).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked95
  · exact head_checked96
  · exact head_checked97
  · exact head_checked98
  · exact head_checked99
  · exact head_checked100

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
