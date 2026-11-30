import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow432 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨432, by decide +kernel⟩

private theorem seedRow432_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow432 = true := by
  decide +kernel

private def seedRow433 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨433, by decide +kernel⟩

private theorem seedRow433_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow433 = true := by
  decide +kernel

theorem secondNear_suffix_slice_056 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 432).take 2).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow432_checked
  · exact seedRow433_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
