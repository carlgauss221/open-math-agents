import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head223 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨223, by decide +kernel⟩

private theorem head_checked223 : eighthHeadCheck 57541523968855453 25364273089539473407 head223 = true := by
  decide +kernel

private def head224 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨224, by decide +kernel⟩

private theorem head_checked224 : eighthHeadCheck 57541523968855453 25364273089539473407 head224 = true := by
  decide +kernel

private def head225 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨225, by decide +kernel⟩

private theorem head_checked225 : eighthHeadCheck 57541523968855453 25364273089539473407 head225 = true := by
  decide +kernel

private def head226 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨226, by decide +kernel⟩

private theorem head_checked226 : eighthHeadCheck 57541523968855453 25364273089539473407 head226 = true := by
  decide +kernel

private def head227 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨227, by decide +kernel⟩

private theorem head_checked227 : eighthHeadCheck 57541523968855453 25364273089539473407 head227 = true := by
  decide +kernel

private def head228 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨228, by decide +kernel⟩

private theorem head_checked228 : eighthHeadCheck 57541523968855453 25364273089539473407 head228 = true := by
  decide +kernel

private def head229 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨229, by decide +kernel⟩

private theorem head_checked229 : eighthHeadCheck 57541523968855453 25364273089539473407 head229 = true := by
  decide +kernel

private def head230 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨230, by decide +kernel⟩

private theorem head_checked230 : eighthHeadCheck 57541523968855453 25364273089539473407 head230 = true := by
  decide +kernel

private def head231 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨231, by decide +kernel⟩

private theorem head_checked231 : eighthHeadCheck 57541523968855453 25364273089539473407 head231 = true := by
  decide +kernel

private def head232 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨232, by decide +kernel⟩

private theorem head_checked232 : eighthHeadCheck 57541523968855453 25364273089539473407 head232 = true := by
  decide +kernel

private def head233 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨233, by decide +kernel⟩

private theorem head_233_part_0 :
    (((eighthFourthChoices 57541523968855453 25364273089539473407 head233).drop 0).take 5).all (eighthFourthCheck 57541523968855453 25364273089539473407 head233) = true := by
  decide +kernel

private theorem head_233_part_1 :
    (((eighthFourthChoices 57541523968855453 25364273089539473407 head233).drop 5).take 7).all (eighthFourthCheck 57541523968855453 25364273089539473407 head233) = true := by
  decide +kernel

private theorem head_checked233 : eighthHeadCheck 57541523968855453 25364273089539473407 head233 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523968855453 25364273089539473407 head233).drop 0).all (eighthFourthCheck 57541523968855453 25364273089539473407 head233) = true
  refine all_of_verified_fourth_slice head_233_part_0 ?_
  change ((eighthFourthChoices 57541523968855453 25364273089539473407 head233).drop 5).all (eighthFourthCheck 57541523968855453 25364273089539473407 head233) = true
  refine all_of_verified_fourth_slice head_233_part_1 ?_
  change ((eighthFourthChoices 57541523968855453 25364273089539473407 head233).drop 12).all (eighthFourthCheck 57541523968855453 25364273089539473407 head233) = true
  decide +kernel

theorem secondNear_suffix_slice_020 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 223).take 11).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked223
  · exact head_checked224
  · exact head_checked225
  · exact head_checked226
  · exact head_checked227
  · exact head_checked228
  · exact head_checked229
  · exact head_checked230
  · exact head_checked231
  · exact head_checked232
  · exact head_checked233

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
