import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head205 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨205, by decide +kernel⟩

private theorem head_205_part_0 :
    (((eighthFourthChoices 57541523968855453 25364273089539473407 head205).drop 0).take 5).all (eighthFourthCheck 57541523968855453 25364273089539473407 head205) = true := by
  decide +kernel

private theorem head_205_part_1 :
    (((eighthFourthChoices 57541523968855453 25364273089539473407 head205).drop 5).take 7).all (eighthFourthCheck 57541523968855453 25364273089539473407 head205) = true := by
  decide +kernel

private theorem head_205_part_2 :
    (((eighthFourthChoices 57541523968855453 25364273089539473407 head205).drop 12).take 1).all (eighthFourthCheck 57541523968855453 25364273089539473407 head205) = true := by
  decide +kernel

private theorem head_checked205 : eighthHeadCheck 57541523968855453 25364273089539473407 head205 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523968855453 25364273089539473407 head205).drop 0).all (eighthFourthCheck 57541523968855453 25364273089539473407 head205) = true
  refine all_of_verified_fourth_slice head_205_part_0 ?_
  change ((eighthFourthChoices 57541523968855453 25364273089539473407 head205).drop 5).all (eighthFourthCheck 57541523968855453 25364273089539473407 head205) = true
  refine all_of_verified_fourth_slice head_205_part_1 ?_
  change ((eighthFourthChoices 57541523968855453 25364273089539473407 head205).drop 12).all (eighthFourthCheck 57541523968855453 25364273089539473407 head205) = true
  refine all_of_verified_fourth_slice head_205_part_2 ?_
  change ((eighthFourthChoices 57541523968855453 25364273089539473407 head205).drop 13).all (eighthFourthCheck 57541523968855453 25364273089539473407 head205) = true
  decide +kernel

private def head206 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨206, by decide +kernel⟩

private theorem head_checked206 : eighthHeadCheck 57541523968855453 25364273089539473407 head206 = true := by
  decide +kernel

private def head207 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨207, by decide +kernel⟩

private theorem head_checked207 : eighthHeadCheck 57541523968855453 25364273089539473407 head207 = true := by
  decide +kernel

private def head208 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨208, by decide +kernel⟩

private theorem head_checked208 : eighthHeadCheck 57541523968855453 25364273089539473407 head208 = true := by
  decide +kernel

private def head209 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨209, by decide +kernel⟩

private theorem head_checked209 : eighthHeadCheck 57541523968855453 25364273089539473407 head209 = true := by
  decide +kernel

private def head210 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨210, by decide +kernel⟩

private theorem head_checked210 : eighthHeadCheck 57541523968855453 25364273089539473407 head210 = true := by
  decide +kernel

private def head211 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨211, by decide +kernel⟩

private theorem head_checked211 : eighthHeadCheck 57541523968855453 25364273089539473407 head211 = true := by
  decide +kernel

theorem secondNear_suffix_slice_018 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 205).take 7).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked205
  · exact head_checked206
  · exact head_checked207
  · exact head_checked208
  · exact head_checked209
  · exact head_checked210
  · exact head_checked211

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
