import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow330 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨330, by decide +kernel⟩

private theorem seedRow330_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow330 = true := by
  decide +kernel

private def seedRow331 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨331, by decide +kernel⟩

private theorem seedRow331_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow331 = true := by
  decide +kernel

private def seedRow332 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨332, by decide +kernel⟩

private theorem seedRow332_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow332 = true := by
  decide +kernel

private def seedRow333 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨333, by decide +kernel⟩

private theorem seedRow333_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow333 = true := by
  decide +kernel

private def seedRow334 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨334, by decide +kernel⟩

private theorem seedRow334_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow334 = true := by
  decide +kernel

private def seedRow335 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨335, by decide +kernel⟩

private theorem seedRow335_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow335 = true := by
  decide +kernel

private def seedRow336 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨336, by decide +kernel⟩

private theorem seedRow336_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow336 = true := by
  decide +kernel

private def seedRow337 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨337, by decide +kernel⟩

private theorem seedRow337_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow337 = true := by
  decide +kernel

private def seedRow338 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨338, by decide +kernel⟩

private theorem seedRow338_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow338 = true := by
  decide +kernel

private def seedRow339 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨339, by decide +kernel⟩

private theorem seedRow339_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow339 = true := by
  decide +kernel

private def seedRow340 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨340, by decide +kernel⟩

private theorem seedRow340_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow340 = true := by
  decide +kernel

private def seedRow341 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨341, by decide +kernel⟩

private theorem seedRow341_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow341 = true := by
  decide +kernel

private def seedRow342 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨342, by decide +kernel⟩

private theorem seedRow342_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow342 = true := by
  decide +kernel

private def seedRow343 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨343, by decide +kernel⟩

private theorem seedRow343_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow343 = true := by
  decide +kernel

theorem secondNear_suffix_slice_049 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 330).take 14).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow330_checked
  · exact seedRow331_checked
  · exact seedRow332_checked
  · exact seedRow333_checked
  · exact seedRow334_checked
  · exact seedRow335_checked
  · exact seedRow336_checked
  · exact seedRow337_checked
  · exact seedRow338_checked
  · exact seedRow339_checked
  · exact seedRow340_checked
  · exact seedRow341_checked
  · exact seedRow342_checked
  · exact seedRow343_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
