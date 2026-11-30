import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head360 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨360, by decide +kernel⟩

private theorem head_checked360 : eighthHeadCheck 57541523968855453 25364273089539473407 head360 = true := by
  decide +kernel

private def head361 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨361, by decide +kernel⟩

private theorem head_checked361 : eighthHeadCheck 57541523968855453 25364273089539473407 head361 = true := by
  decide +kernel

private def head362 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨362, by decide +kernel⟩

private theorem head_checked362 : eighthHeadCheck 57541523968855453 25364273089539473407 head362 = true := by
  decide +kernel

private def head363 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨363, by decide +kernel⟩

private theorem head_checked363 : eighthHeadCheck 57541523968855453 25364273089539473407 head363 = true := by
  decide +kernel

private def head364 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨364, by decide +kernel⟩

private theorem head_checked364 : eighthHeadCheck 57541523968855453 25364273089539473407 head364 = true := by
  decide +kernel

private def head365 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨365, by decide +kernel⟩

private theorem head_checked365 : eighthHeadCheck 57541523968855453 25364273089539473407 head365 = true := by
  decide +kernel

private def head366 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨366, by decide +kernel⟩

private theorem head_checked366 : eighthHeadCheck 57541523968855453 25364273089539473407 head366 = true := by
  decide +kernel

private def head367 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨367, by decide +kernel⟩

private theorem head_checked367 : eighthHeadCheck 57541523968855453 25364273089539473407 head367 = true := by
  decide +kernel

private def head368 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨368, by decide +kernel⟩

private theorem head_checked368 : eighthHeadCheck 57541523968855453 25364273089539473407 head368 = true := by
  decide +kernel

private def head369 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨369, by decide +kernel⟩

private theorem head_checked369 : eighthHeadCheck 57541523968855453 25364273089539473407 head369 = true := by
  decide +kernel

private def head370 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨370, by decide +kernel⟩

private theorem head_checked370 : eighthHeadCheck 57541523968855453 25364273089539473407 head370 = true := by
  decide +kernel

private def head371 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨371, by decide +kernel⟩

private theorem head_checked371 : eighthHeadCheck 57541523968855453 25364273089539473407 head371 = true := by
  decide +kernel

private def head372 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨372, by decide +kernel⟩

private theorem head_checked372 : eighthHeadCheck 57541523968855453 25364273089539473407 head372 = true := by
  decide +kernel

private def head373 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨373, by decide +kernel⟩

private theorem head_checked373 : eighthHeadCheck 57541523968855453 25364273089539473407 head373 = true := by
  decide +kernel

theorem secondNear_suffix_slice_031 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 360).take 14).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked360
  · exact head_checked361
  · exact head_checked362
  · exact head_checked363
  · exact head_checked364
  · exact head_checked365
  · exact head_checked366
  · exact head_checked367
  · exact head_checked368
  · exact head_checked369
  · exact head_checked370
  · exact head_checked371
  · exact head_checked372
  · exact head_checked373

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
