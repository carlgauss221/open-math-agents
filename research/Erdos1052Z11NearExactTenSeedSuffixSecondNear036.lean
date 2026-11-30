import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow237 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨237, by decide +kernel⟩

private theorem seedRow237_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow237 = true := by
  decide +kernel

private def seedRow238 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨238, by decide +kernel⟩

private theorem seedRow238_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow238 = true := by
  decide +kernel

private def seedRow239 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨239, by decide +kernel⟩

private theorem seedRow239_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow239 = true := by
  decide +kernel

private def seedRow240 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨240, by decide +kernel⟩

private theorem seedRow240_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow240 = true := by
  decide +kernel

private def seedRow241 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨241, by decide +kernel⟩

private theorem seedRow241_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow241 = true := by
  decide +kernel

private def seedRow242 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨242, by decide +kernel⟩

private theorem seedRow242_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow242 = true := by
  decide +kernel

private def seedRow243 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨243, by decide +kernel⟩

private theorem seedRow243_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow243 = true := by
  decide +kernel

private def seedRow244 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨244, by decide +kernel⟩

private theorem seedRow244_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow244 = true := by
  decide +kernel

private def seedRow245 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨245, by decide +kernel⟩

private theorem seedRow245_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow245 = true := by
  decide +kernel

theorem secondNear_suffix_slice_036 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 237).take 9).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow237_checked
  · exact seedRow238_checked
  · exact seedRow239_checked
  · exact seedRow240_checked
  · exact seedRow241_checked
  · exact seedRow242_checked
  · exact seedRow243_checked
  · exact seedRow244_checked
  · exact seedRow245_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
