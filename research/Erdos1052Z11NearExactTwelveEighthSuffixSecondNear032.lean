import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head374 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨374, by decide +kernel⟩

private theorem head_checked374 : eighthHeadCheck 57541523968855453 25364273089539473407 head374 = true := by
  decide +kernel

private def head375 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨375, by decide +kernel⟩

private theorem head_checked375 : eighthHeadCheck 57541523968855453 25364273089539473407 head375 = true := by
  decide +kernel

private def head376 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨376, by decide +kernel⟩

private theorem head_checked376 : eighthHeadCheck 57541523968855453 25364273089539473407 head376 = true := by
  decide +kernel

private def head377 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨377, by decide +kernel⟩

private theorem head_checked377 : eighthHeadCheck 57541523968855453 25364273089539473407 head377 = true := by
  decide +kernel

private def head378 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨378, by decide +kernel⟩

private theorem head_checked378 : eighthHeadCheck 57541523968855453 25364273089539473407 head378 = true := by
  decide +kernel

private def head379 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨379, by decide +kernel⟩

private theorem head_checked379 : eighthHeadCheck 57541523968855453 25364273089539473407 head379 = true := by
  decide +kernel

private def head380 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨380, by decide +kernel⟩

private theorem head_checked380 : eighthHeadCheck 57541523968855453 25364273089539473407 head380 = true := by
  decide +kernel

private def head381 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨381, by decide +kernel⟩

private theorem head_checked381 : eighthHeadCheck 57541523968855453 25364273089539473407 head381 = true := by
  decide +kernel

private def head382 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨382, by decide +kernel⟩

private theorem head_checked382 : eighthHeadCheck 57541523968855453 25364273089539473407 head382 = true := by
  decide +kernel

private def head383 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨383, by decide +kernel⟩

private theorem head_checked383 : eighthHeadCheck 57541523968855453 25364273089539473407 head383 = true := by
  decide +kernel

private def head384 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨384, by decide +kernel⟩

private theorem head_checked384 : eighthHeadCheck 57541523968855453 25364273089539473407 head384 = true := by
  decide +kernel

private def head385 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨385, by decide +kernel⟩

private theorem head_checked385 : eighthHeadCheck 57541523968855453 25364273089539473407 head385 = true := by
  decide +kernel

private def head386 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨386, by decide +kernel⟩

private theorem head_checked386 : eighthHeadCheck 57541523968855453 25364273089539473407 head386 = true := by
  decide +kernel

private def head387 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨387, by decide +kernel⟩

private theorem head_checked387 : eighthHeadCheck 57541523968855453 25364273089539473407 head387 = true := by
  decide +kernel

private def head388 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨388, by decide +kernel⟩

private theorem head_checked388 : eighthHeadCheck 57541523968855453 25364273089539473407 head388 = true := by
  decide +kernel

private def head389 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨389, by decide +kernel⟩

private theorem head_checked389 : eighthHeadCheck 57541523968855453 25364273089539473407 head389 = true := by
  decide +kernel

theorem secondNear_suffix_slice_032 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 374).take 16).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked374
  · exact head_checked375
  · exact head_checked376
  · exact head_checked377
  · exact head_checked378
  · exact head_checked379
  · exact head_checked380
  · exact head_checked381
  · exact head_checked382
  · exact head_checked383
  · exact head_checked384
  · exact head_checked385
  · exact head_checked386
  · exact head_checked387
  · exact head_checked388
  · exact head_checked389

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
