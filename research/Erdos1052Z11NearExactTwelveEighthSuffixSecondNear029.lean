import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head325 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨325, by decide +kernel⟩

private theorem head_checked325 : eighthHeadCheck 57541523968855453 25364273089539473407 head325 = true := by
  decide +kernel

private def head326 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨326, by decide +kernel⟩

private theorem head_checked326 : eighthHeadCheck 57541523968855453 25364273089539473407 head326 = true := by
  decide +kernel

private def head327 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨327, by decide +kernel⟩

private theorem head_checked327 : eighthHeadCheck 57541523968855453 25364273089539473407 head327 = true := by
  decide +kernel

private def head328 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨328, by decide +kernel⟩

private theorem head_checked328 : eighthHeadCheck 57541523968855453 25364273089539473407 head328 = true := by
  decide +kernel

private def head329 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨329, by decide +kernel⟩

private theorem head_checked329 : eighthHeadCheck 57541523968855453 25364273089539473407 head329 = true := by
  decide +kernel

private def head330 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨330, by decide +kernel⟩

private theorem head_checked330 : eighthHeadCheck 57541523968855453 25364273089539473407 head330 = true := by
  decide +kernel

private def head331 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨331, by decide +kernel⟩

private theorem head_checked331 : eighthHeadCheck 57541523968855453 25364273089539473407 head331 = true := by
  decide +kernel

private def head332 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨332, by decide +kernel⟩

private theorem head_checked332 : eighthHeadCheck 57541523968855453 25364273089539473407 head332 = true := by
  decide +kernel

private def head333 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨333, by decide +kernel⟩

private theorem head_checked333 : eighthHeadCheck 57541523968855453 25364273089539473407 head333 = true := by
  decide +kernel

private def head334 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨334, by decide +kernel⟩

private theorem head_checked334 : eighthHeadCheck 57541523968855453 25364273089539473407 head334 = true := by
  decide +kernel

private def head335 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨335, by decide +kernel⟩

private theorem head_checked335 : eighthHeadCheck 57541523968855453 25364273089539473407 head335 = true := by
  decide +kernel

private def head336 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨336, by decide +kernel⟩

private theorem head_checked336 : eighthHeadCheck 57541523968855453 25364273089539473407 head336 = true := by
  decide +kernel

private def head337 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨337, by decide +kernel⟩

private theorem head_checked337 : eighthHeadCheck 57541523968855453 25364273089539473407 head337 = true := by
  decide +kernel

private def head338 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨338, by decide +kernel⟩

private theorem head_checked338 : eighthHeadCheck 57541523968855453 25364273089539473407 head338 = true := by
  decide +kernel

private def head339 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨339, by decide +kernel⟩

private theorem head_checked339 : eighthHeadCheck 57541523968855453 25364273089539473407 head339 = true := by
  decide +kernel

private def head340 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨340, by decide +kernel⟩

private theorem head_checked340 : eighthHeadCheck 57541523968855453 25364273089539473407 head340 = true := by
  decide +kernel

theorem secondNear_suffix_slice_029 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 325).take 16).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked325
  · exact head_checked326
  · exact head_checked327
  · exact head_checked328
  · exact head_checked329
  · exact head_checked330
  · exact head_checked331
  · exact head_checked332
  · exact head_checked333
  · exact head_checked334
  · exact head_checked335
  · exact head_checked336
  · exact head_checked337
  · exact head_checked338
  · exact head_checked339
  · exact head_checked340

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
