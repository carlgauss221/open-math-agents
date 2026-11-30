import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow391 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨391, by decide +kernel⟩

private theorem seedRow391_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow391 = true := by
  decide +kernel

private def seedRow392 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨392, by decide +kernel⟩

private theorem seedRow392_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow392 = true := by
  decide +kernel

private def seedRow393 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨393, by decide +kernel⟩

private theorem seedRow393_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow393 = true := by
  decide +kernel

private def seedRow394 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨394, by decide +kernel⟩

private theorem seedRow394_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow394 = true := by
  decide +kernel

private def seedRow395 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨395, by decide +kernel⟩

private theorem seedRow395_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow395 = true := by
  decide +kernel

private def seedRow396 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨396, by decide +kernel⟩

private theorem seedRow396_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow396 = true := by
  decide +kernel

private def seedRow397 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨397, by decide +kernel⟩

private theorem seedRow397_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow397 = true := by
  decide +kernel

private def seedRow398 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨398, by decide +kernel⟩

private theorem seedRow398_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow398 = true := by
  decide +kernel

private def seedRow399 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨399, by decide +kernel⟩

private theorem seedRow399_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow399 = true := by
  decide +kernel

private def seedRow400 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨400, by decide +kernel⟩

private theorem seedRow400_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow400 = true := by
  decide +kernel

private def seedRow401 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨401, by decide +kernel⟩

private theorem seedRow401_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow401 = true := by
  decide +kernel

private def seedRow402 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨402, by decide +kernel⟩

private theorem seedRow402_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow402 = true := by
  decide +kernel

private def seedRow403 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨403, by decide +kernel⟩

private theorem seedRow403_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow403 = true := by
  decide +kernel

private def seedRow404 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨404, by decide +kernel⟩

private theorem seedRow404_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow404 = true := by
  decide +kernel

private def seedRow405 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨405, by decide +kernel⟩

private theorem seedRow405_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow405 = true := by
  decide +kernel

private def seedRow406 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨406, by decide +kernel⟩

private theorem seedRow406_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow406 = true := by
  decide +kernel

private def seedRow407 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨407, by decide +kernel⟩

private theorem seedRow407_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow407 = true := by
  decide +kernel

private def seedRow408 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨408, by decide +kernel⟩

private theorem seedRow408_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow408 = true := by
  decide +kernel

theorem secondNear_suffix_slice_054 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 391).take 18).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow391_checked
  · exact seedRow392_checked
  · exact seedRow393_checked
  · exact seedRow394_checked
  · exact seedRow395_checked
  · exact seedRow396_checked
  · exact seedRow397_checked
  · exact seedRow398_checked
  · exact seedRow399_checked
  · exact seedRow400_checked
  · exact seedRow401_checked
  · exact seedRow402_checked
  · exact seedRow403_checked
  · exact seedRow404_checked
  · exact seedRow405_checked
  · exact seedRow406_checked
  · exact seedRow407_checked
  · exact seedRow408_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
