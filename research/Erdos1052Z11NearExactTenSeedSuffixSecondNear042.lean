import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow276 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨276, by decide +kernel⟩

private theorem seedRow276_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow276 = true := by
  decide +kernel

private def seedRow277 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨277, by decide +kernel⟩

private theorem seedRow277_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow277 = true := by
  decide +kernel

private def seedRow278 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨278, by decide +kernel⟩

private theorem seedRow278_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow278 = true := by
  decide +kernel

private def seedRow279 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨279, by decide +kernel⟩

private theorem seedRow279_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow279 = true := by
  decide +kernel

private def seedRow280 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨280, by decide +kernel⟩

private theorem seedRow280_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow280 = true := by
  decide +kernel

private def seedRow281 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨281, by decide +kernel⟩

private theorem seedRow281_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow281 = true := by
  decide +kernel

private def seedRow282 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨282, by decide +kernel⟩

private theorem seedRow282_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow282 = true := by
  decide +kernel

private def seedRow283 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨283, by decide +kernel⟩

private theorem seedRow283_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow283 = true := by
  decide +kernel

private def seedRow284 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨284, by decide +kernel⟩

private theorem seedRow284_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow284 = true := by
  decide +kernel

private def seedRow285 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨285, by decide +kernel⟩

private theorem seedRow285_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow285 = true := by
  decide +kernel

private def seedRow286 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨286, by decide +kernel⟩

private theorem seedRow286_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow286 = true := by
  decide +kernel

theorem secondNear_suffix_slice_042 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 276).take 11).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow276_checked
  · exact seedRow277_checked
  · exact seedRow278_checked
  · exact seedRow279_checked
  · exact seedRow280_checked
  · exact seedRow281_checked
  · exact seedRow282_checked
  · exact seedRow283_checked
  · exact seedRow284_checked
  · exact seedRow285_checked
  · exact seedRow286_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
