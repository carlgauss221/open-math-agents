import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head390 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨390, by decide +kernel⟩

private theorem head_checked390 : eighthHeadCheck 57541523968855453 25364273089539473407 head390 = true := by
  decide +kernel

private def head391 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨391, by decide +kernel⟩

private theorem head_checked391 : eighthHeadCheck 57541523968855453 25364273089539473407 head391 = true := by
  decide +kernel

private def head392 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨392, by decide +kernel⟩

private theorem head_checked392 : eighthHeadCheck 57541523968855453 25364273089539473407 head392 = true := by
  decide +kernel

private def head393 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨393, by decide +kernel⟩

private theorem head_checked393 : eighthHeadCheck 57541523968855453 25364273089539473407 head393 = true := by
  decide +kernel

private def head394 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨394, by decide +kernel⟩

private theorem head_checked394 : eighthHeadCheck 57541523968855453 25364273089539473407 head394 = true := by
  decide +kernel

private def head395 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨395, by decide +kernel⟩

private theorem head_checked395 : eighthHeadCheck 57541523968855453 25364273089539473407 head395 = true := by
  decide +kernel

private def head396 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨396, by decide +kernel⟩

private theorem head_checked396 : eighthHeadCheck 57541523968855453 25364273089539473407 head396 = true := by
  decide +kernel

private def head397 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨397, by decide +kernel⟩

private theorem head_checked397 : eighthHeadCheck 57541523968855453 25364273089539473407 head397 = true := by
  decide +kernel

private def head398 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨398, by decide +kernel⟩

private theorem head_checked398 : eighthHeadCheck 57541523968855453 25364273089539473407 head398 = true := by
  decide +kernel

private def head399 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨399, by decide +kernel⟩

private theorem head_checked399 : eighthHeadCheck 57541523968855453 25364273089539473407 head399 = true := by
  decide +kernel

private def head400 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨400, by decide +kernel⟩

private theorem head_checked400 : eighthHeadCheck 57541523968855453 25364273089539473407 head400 = true := by
  decide +kernel

private def head401 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨401, by decide +kernel⟩

private theorem head_checked401 : eighthHeadCheck 57541523968855453 25364273089539473407 head401 = true := by
  decide +kernel

private def head402 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨402, by decide +kernel⟩

private theorem head_checked402 : eighthHeadCheck 57541523968855453 25364273089539473407 head402 = true := by
  decide +kernel

private def head403 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨403, by decide +kernel⟩

private theorem head_checked403 : eighthHeadCheck 57541523968855453 25364273089539473407 head403 = true := by
  decide +kernel

private def head404 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨404, by decide +kernel⟩

private theorem head_checked404 : eighthHeadCheck 57541523968855453 25364273089539473407 head404 = true := by
  decide +kernel

private def head405 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨405, by decide +kernel⟩

private theorem head_checked405 : eighthHeadCheck 57541523968855453 25364273089539473407 head405 = true := by
  decide +kernel

private def head406 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨406, by decide +kernel⟩

private theorem head_checked406 : eighthHeadCheck 57541523968855453 25364273089539473407 head406 = true := by
  decide +kernel

private def head407 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨407, by decide +kernel⟩

private theorem head_checked407 : eighthHeadCheck 57541523968855453 25364273089539473407 head407 = true := by
  decide +kernel

private def head408 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨408, by decide +kernel⟩

private theorem head_checked408 : eighthHeadCheck 57541523968855453 25364273089539473407 head408 = true := by
  decide +kernel

theorem secondNear_suffix_slice_033 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 390).take 19).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked390
  · exact head_checked391
  · exact head_checked392
  · exact head_checked393
  · exact head_checked394
  · exact head_checked395
  · exact head_checked396
  · exact head_checked397
  · exact head_checked398
  · exact head_checked399
  · exact head_checked400
  · exact head_checked401
  · exact head_checked402
  · exact head_checked403
  · exact head_checked404
  · exact head_checked405
  · exact head_checked406
  · exact head_checked407
  · exact head_checked408

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
