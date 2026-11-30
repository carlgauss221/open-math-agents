import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow393 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨393, by decide +kernel⟩

private theorem seedRow393_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow393 = true := by
  decide +kernel

private def seedRow394 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨394, by decide +kernel⟩

private theorem seedRow394_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow394 = true := by
  decide +kernel

private def seedRow395 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨395, by decide +kernel⟩

private theorem seedRow395_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow395 = true := by
  decide +kernel

private def seedRow396 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨396, by decide +kernel⟩

private theorem seedRow396_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow396 = true := by
  decide +kernel

private def seedRow397 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨397, by decide +kernel⟩

private theorem seedRow397_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow397 = true := by
  decide +kernel

private def seedRow398 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨398, by decide +kernel⟩

private theorem seedRow398_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow398 = true := by
  decide +kernel

theorem firstNear_suffix_slice_079 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 393).take 6).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow393_checked
  · exact seedRow394_checked
  · exact seedRow395_checked
  · exact seedRow396_checked
  · exact seedRow397_checked
  · exact seedRow398_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
