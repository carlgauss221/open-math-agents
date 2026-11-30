import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head314 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨314, by decide +kernel⟩

private theorem head_checked314 : eighthHeadCheck 57541523968855453 25364273089539473407 head314 = true := by
  decide +kernel

private def head315 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨315, by decide +kernel⟩

private theorem head_checked315 : eighthHeadCheck 57541523968855453 25364273089539473407 head315 = true := by
  decide +kernel

private def head316 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨316, by decide +kernel⟩

private theorem head_checked316 : eighthHeadCheck 57541523968855453 25364273089539473407 head316 = true := by
  decide +kernel

private def head317 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨317, by decide +kernel⟩

private theorem head_checked317 : eighthHeadCheck 57541523968855453 25364273089539473407 head317 = true := by
  decide +kernel

private def head318 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨318, by decide +kernel⟩

private theorem head_checked318 : eighthHeadCheck 57541523968855453 25364273089539473407 head318 = true := by
  decide +kernel

private def head319 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨319, by decide +kernel⟩

private theorem head_checked319 : eighthHeadCheck 57541523968855453 25364273089539473407 head319 = true := by
  decide +kernel

private def head320 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨320, by decide +kernel⟩

private theorem head_checked320 : eighthHeadCheck 57541523968855453 25364273089539473407 head320 = true := by
  decide +kernel

private def head321 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨321, by decide +kernel⟩

private theorem head_checked321 : eighthHeadCheck 57541523968855453 25364273089539473407 head321 = true := by
  decide +kernel

private def head322 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨322, by decide +kernel⟩

private theorem head_checked322 : eighthHeadCheck 57541523968855453 25364273089539473407 head322 = true := by
  decide +kernel

private def head323 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨323, by decide +kernel⟩

private theorem head_checked323 : eighthHeadCheck 57541523968855453 25364273089539473407 head323 = true := by
  decide +kernel

private def head324 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨324, by decide +kernel⟩

private theorem head_checked324 : eighthHeadCheck 57541523968855453 25364273089539473407 head324 = true := by
  decide +kernel

theorem secondNear_suffix_slice_028 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 314).take 11).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked314
  · exact head_checked315
  · exact head_checked316
  · exact head_checked317
  · exact head_checked318
  · exact head_checked319
  · exact head_checked320
  · exact head_checked321
  · exact head_checked322
  · exact head_checked323
  · exact head_checked324

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
