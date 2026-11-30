import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow2 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨2, by decide +kernel⟩

private theorem seedRow2_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow2 = true := by
  decide +kernel

private def seedRow3 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨3, by decide +kernel⟩

private theorem seedRow3_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow3 = true := by
  decide +kernel

private def seedRow4 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨4, by decide +kernel⟩

private theorem seedRow4_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow4 = true := by
  decide +kernel

private def seedRow5 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨5, by decide +kernel⟩

private theorem seedRow5_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow5 = true := by
  decide +kernel

private def seedRow6 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨6, by decide +kernel⟩

private theorem seedRow6_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow6 = true := by
  decide +kernel

private def seedRow7 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨7, by decide +kernel⟩

private theorem seedRow7_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow7 = true := by
  decide +kernel

theorem firstNear_suffix_slice_001 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 2).take 6).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow2_checked
  · exact seedRow3_checked
  · exact seedRow4_checked
  · exact seedRow5_checked
  · exact seedRow6_checked
  · exact seedRow7_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
