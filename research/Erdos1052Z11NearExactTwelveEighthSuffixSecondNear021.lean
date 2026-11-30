import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head234 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨234, by decide +kernel⟩

private theorem head_checked234 : eighthHeadCheck 57541523968855453 25364273089539473407 head234 = true := by
  decide +kernel

private def head235 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨235, by decide +kernel⟩

private theorem head_235_part_0 :
    (((eighthFourthChoices 57541523968855453 25364273089539473407 head235).drop 0).take 6).all (eighthFourthCheck 57541523968855453 25364273089539473407 head235) = true := by
  decide +kernel

private theorem head_235_part_1 :
    (((eighthFourthChoices 57541523968855453 25364273089539473407 head235).drop 6).take 7).all (eighthFourthCheck 57541523968855453 25364273089539473407 head235) = true := by
  decide +kernel

private theorem head_checked235 : eighthHeadCheck 57541523968855453 25364273089539473407 head235 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523968855453 25364273089539473407 head235).drop 0).all (eighthFourthCheck 57541523968855453 25364273089539473407 head235) = true
  refine all_of_verified_fourth_slice head_235_part_0 ?_
  change ((eighthFourthChoices 57541523968855453 25364273089539473407 head235).drop 6).all (eighthFourthCheck 57541523968855453 25364273089539473407 head235) = true
  refine all_of_verified_fourth_slice head_235_part_1 ?_
  change ((eighthFourthChoices 57541523968855453 25364273089539473407 head235).drop 13).all (eighthFourthCheck 57541523968855453 25364273089539473407 head235) = true
  decide +kernel

private def head236 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨236, by decide +kernel⟩

private theorem head_checked236 : eighthHeadCheck 57541523968855453 25364273089539473407 head236 = true := by
  decide +kernel

private def head237 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨237, by decide +kernel⟩

private theorem head_checked237 : eighthHeadCheck 57541523968855453 25364273089539473407 head237 = true := by
  decide +kernel

private def head238 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨238, by decide +kernel⟩

private theorem head_checked238 : eighthHeadCheck 57541523968855453 25364273089539473407 head238 = true := by
  decide +kernel

private def head239 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨239, by decide +kernel⟩

private theorem head_checked239 : eighthHeadCheck 57541523968855453 25364273089539473407 head239 = true := by
  decide +kernel

private def head240 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨240, by decide +kernel⟩

private theorem head_checked240 : eighthHeadCheck 57541523968855453 25364273089539473407 head240 = true := by
  decide +kernel

private def head241 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨241, by decide +kernel⟩

private theorem head_checked241 : eighthHeadCheck 57541523968855453 25364273089539473407 head241 = true := by
  decide +kernel

theorem secondNear_suffix_slice_021 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 234).take 8).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked234
  · exact head_checked235
  · exact head_checked236
  · exact head_checked237
  · exact head_checked238
  · exact head_checked239
  · exact head_checked240
  · exact head_checked241

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
