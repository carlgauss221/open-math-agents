import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head341 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨341, by decide +kernel⟩

private theorem head_checked341 : eighthHeadCheck 57541523968855453 25364273089539473407 head341 = true := by
  decide +kernel

private def head342 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨342, by decide +kernel⟩

private theorem head_checked342 : eighthHeadCheck 57541523968855453 25364273089539473407 head342 = true := by
  decide +kernel

private def head343 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨343, by decide +kernel⟩

private theorem head_checked343 : eighthHeadCheck 57541523968855453 25364273089539473407 head343 = true := by
  decide +kernel

private def head344 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨344, by decide +kernel⟩

private theorem head_checked344 : eighthHeadCheck 57541523968855453 25364273089539473407 head344 = true := by
  decide +kernel

private def head345 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨345, by decide +kernel⟩

private theorem head_checked345 : eighthHeadCheck 57541523968855453 25364273089539473407 head345 = true := by
  decide +kernel

private def head346 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨346, by decide +kernel⟩

private theorem head_checked346 : eighthHeadCheck 57541523968855453 25364273089539473407 head346 = true := by
  decide +kernel

private def head347 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨347, by decide +kernel⟩

private theorem head_checked347 : eighthHeadCheck 57541523968855453 25364273089539473407 head347 = true := by
  decide +kernel

private def head348 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨348, by decide +kernel⟩

private theorem head_checked348 : eighthHeadCheck 57541523968855453 25364273089539473407 head348 = true := by
  decide +kernel

private def head349 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨349, by decide +kernel⟩

private theorem head_checked349 : eighthHeadCheck 57541523968855453 25364273089539473407 head349 = true := by
  decide +kernel

private def head350 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨350, by decide +kernel⟩

private theorem head_checked350 : eighthHeadCheck 57541523968855453 25364273089539473407 head350 = true := by
  decide +kernel

private def head351 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨351, by decide +kernel⟩

private theorem head_checked351 : eighthHeadCheck 57541523968855453 25364273089539473407 head351 = true := by
  decide +kernel

private def head352 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨352, by decide +kernel⟩

private theorem head_checked352 : eighthHeadCheck 57541523968855453 25364273089539473407 head352 = true := by
  decide +kernel

private def head353 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨353, by decide +kernel⟩

private theorem head_checked353 : eighthHeadCheck 57541523968855453 25364273089539473407 head353 = true := by
  decide +kernel

private def head354 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨354, by decide +kernel⟩

private theorem head_checked354 : eighthHeadCheck 57541523968855453 25364273089539473407 head354 = true := by
  decide +kernel

private def head355 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨355, by decide +kernel⟩

private theorem head_checked355 : eighthHeadCheck 57541523968855453 25364273089539473407 head355 = true := by
  decide +kernel

private def head356 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨356, by decide +kernel⟩

private theorem head_checked356 : eighthHeadCheck 57541523968855453 25364273089539473407 head356 = true := by
  decide +kernel

private def head357 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨357, by decide +kernel⟩

private theorem head_checked357 : eighthHeadCheck 57541523968855453 25364273089539473407 head357 = true := by
  decide +kernel

private def head358 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨358, by decide +kernel⟩

private theorem head_checked358 : eighthHeadCheck 57541523968855453 25364273089539473407 head358 = true := by
  decide +kernel

private def head359 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨359, by decide +kernel⟩

private theorem head_checked359 : eighthHeadCheck 57541523968855453 25364273089539473407 head359 = true := by
  decide +kernel

theorem secondNear_suffix_slice_030 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 341).take 19).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked341
  · exact head_checked342
  · exact head_checked343
  · exact head_checked344
  · exact head_checked345
  · exact head_checked346
  · exact head_checked347
  · exact head_checked348
  · exact head_checked349
  · exact head_checked350
  · exact head_checked351
  · exact head_checked352
  · exact head_checked353
  · exact head_checked354
  · exact head_checked355
  · exact head_checked356
  · exact head_checked357
  · exact head_checked358
  · exact head_checked359

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
