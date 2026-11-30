import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head242 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨242, by decide +kernel⟩

private theorem head_checked242 : eighthHeadCheck 57541523968855453 25364273089539473407 head242 = true := by
  decide +kernel

private def head243 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨243, by decide +kernel⟩

private theorem head_checked243 : eighthHeadCheck 57541523968855453 25364273089539473407 head243 = true := by
  decide +kernel

private def head244 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨244, by decide +kernel⟩

private theorem head_checked244 : eighthHeadCheck 57541523968855453 25364273089539473407 head244 = true := by
  decide +kernel

private def head245 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨245, by decide +kernel⟩

private theorem head_checked245 : eighthHeadCheck 57541523968855453 25364273089539473407 head245 = true := by
  decide +kernel

private def head246 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨246, by decide +kernel⟩

private theorem head_246_part_0 :
    (((eighthFourthChoices 57541523968855453 25364273089539473407 head246).drop 0).take 4).all (eighthFourthCheck 57541523968855453 25364273089539473407 head246) = true := by
  decide +kernel

private theorem head_246_part_1 :
    (((eighthFourthChoices 57541523968855453 25364273089539473407 head246).drop 4).take 7).all (eighthFourthCheck 57541523968855453 25364273089539473407 head246) = true := by
  decide +kernel

private theorem head_checked246 : eighthHeadCheck 57541523968855453 25364273089539473407 head246 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523968855453 25364273089539473407 head246).drop 0).all (eighthFourthCheck 57541523968855453 25364273089539473407 head246) = true
  refine all_of_verified_fourth_slice head_246_part_0 ?_
  change ((eighthFourthChoices 57541523968855453 25364273089539473407 head246).drop 4).all (eighthFourthCheck 57541523968855453 25364273089539473407 head246) = true
  refine all_of_verified_fourth_slice head_246_part_1 ?_
  change ((eighthFourthChoices 57541523968855453 25364273089539473407 head246).drop 11).all (eighthFourthCheck 57541523968855453 25364273089539473407 head246) = true
  decide +kernel

private def head247 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨247, by decide +kernel⟩

private theorem head_checked247 : eighthHeadCheck 57541523968855453 25364273089539473407 head247 = true := by
  decide +kernel

private def head248 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨248, by decide +kernel⟩

private theorem head_checked248 : eighthHeadCheck 57541523968855453 25364273089539473407 head248 = true := by
  decide +kernel

private def head249 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨249, by decide +kernel⟩

private theorem head_checked249 : eighthHeadCheck 57541523968855453 25364273089539473407 head249 = true := by
  decide +kernel

private def head250 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨250, by decide +kernel⟩

private theorem head_checked250 : eighthHeadCheck 57541523968855453 25364273089539473407 head250 = true := by
  decide +kernel

theorem secondNear_suffix_slice_022 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 242).take 9).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked242
  · exact head_checked243
  · exact head_checked244
  · exact head_checked245
  · exact head_checked246
  · exact head_checked247
  · exact head_checked248
  · exact head_checked249
  · exact head_checked250

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
