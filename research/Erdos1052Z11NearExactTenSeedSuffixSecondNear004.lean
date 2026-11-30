import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow21 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨21, by decide +kernel⟩

private theorem seedRow21_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow21 = true := by
  decide +kernel

private def seedRow22 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨22, by decide +kernel⟩

private theorem seedRow22_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow22 = true := by
  decide +kernel

private def seedRow23 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨23, by decide +kernel⟩

private theorem seedRow23_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow23 = true := by
  decide +kernel

private def seedRow24 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨24, by decide +kernel⟩

private theorem seedRow24_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow24 = true := by
  decide +kernel

private def seedRow25 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨25, by decide +kernel⟩

private theorem seedRow25_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow25 = true := by
  decide +kernel

private def seedRow26 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨26, by decide +kernel⟩

private theorem seedRow26_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow26 = true := by
  decide +kernel

private def seedRow27 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨27, by decide +kernel⟩

private theorem seedRow27_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow27 = true := by
  decide +kernel

theorem secondNear_suffix_slice_004 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 21).take 7).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow21_checked
  · exact seedRow22_checked
  · exact seedRow23_checked
  · exact seedRow24_checked
  · exact seedRow25_checked
  · exact seedRow26_checked
  · exact seedRow27_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
