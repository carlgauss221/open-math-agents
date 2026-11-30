import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow75 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨75, by decide +kernel⟩

private theorem seedRow75_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow75 = true := by
  decide +kernel

private def seedRow76 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨76, by decide +kernel⟩

private theorem seedRow76_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow76 = true := by
  decide +kernel

private def seedRow77 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨77, by decide +kernel⟩

private theorem seedRow77_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow77 = true := by
  decide +kernel

private def seedRow78 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨78, by decide +kernel⟩

private theorem seedRow78_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow78 = true := by
  decide +kernel

private def seedRow79 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨79, by decide +kernel⟩

private theorem seedRow79_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow79 = true := by
  decide +kernel

private def seedRow80 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨80, by decide +kernel⟩

private theorem seedRow80_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow80 = true := by
  decide +kernel

theorem secondNear_suffix_slice_012 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 75).take 6).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow75_checked
  · exact seedRow76_checked
  · exact seedRow77_checked
  · exact seedRow78_checked
  · exact seedRow79_checked
  · exact seedRow80_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
