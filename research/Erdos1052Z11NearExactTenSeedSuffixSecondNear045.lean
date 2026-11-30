import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow304 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨304, by decide +kernel⟩

private theorem seedRow304_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow304 = true := by
  decide +kernel

private def seedRow305 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨305, by decide +kernel⟩

private theorem seedRow305_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow305 = true := by
  decide +kernel

private def seedRow306 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨306, by decide +kernel⟩

private theorem seedRow306_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow306 = true := by
  decide +kernel

private def seedRow307 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨307, by decide +kernel⟩

private theorem seedRow307_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow307 = true := by
  decide +kernel

private def seedRow308 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨308, by decide +kernel⟩

private theorem seedRow308_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow308 = true := by
  decide +kernel

private def seedRow309 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨309, by decide +kernel⟩

private theorem seedRow309_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow309 = true := by
  decide +kernel

private def seedRow310 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨310, by decide +kernel⟩

private theorem seedRow310_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow310 = true := by
  decide +kernel

private def seedRow311 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨311, by decide +kernel⟩

private theorem seedRow311_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow311 = true := by
  decide +kernel

theorem secondNear_suffix_slice_045 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 304).take 8).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow304_checked
  · exact seedRow305_checked
  · exact seedRow306_checked
  · exact seedRow307_checked
  · exact seedRow308_checked
  · exact seedRow309_checked
  · exact seedRow310_checked
  · exact seedRow311_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
