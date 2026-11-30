import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow214 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨214, by decide +kernel⟩

private theorem seedRow214_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow214 = true := by
  decide +kernel

private def seedRow215 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨215, by decide +kernel⟩

private theorem seedRow215_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow215 = true := by
  decide +kernel

private def seedRow216 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨216, by decide +kernel⟩

private theorem seedRow216_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow216 = true := by
  decide +kernel

private def seedRow217 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨217, by decide +kernel⟩

private theorem seedRow217_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow217 = true := by
  decide +kernel

private def seedRow218 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨218, by decide +kernel⟩

private theorem seedRow218_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow218 = true := by
  decide +kernel

private def seedRow219 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨219, by decide +kernel⟩

private theorem seedRow219_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow219 = true := by
  decide +kernel

private def seedRow220 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨220, by decide +kernel⟩

private theorem seedRow220_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow220 = true := by
  decide +kernel

private def seedRow221 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨221, by decide +kernel⟩

private theorem seedRow221_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow221 = true := by
  decide +kernel

private def seedRow222 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨222, by decide +kernel⟩

private theorem seedRow222_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow222 = true := by
  decide +kernel

theorem firstNear_suffix_slice_048 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 214).take 9).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow214_checked
  · exact seedRow215_checked
  · exact seedRow216_checked
  · exact seedRow217_checked
  · exact seedRow218_checked
  · exact seedRow219_checked
  · exact seedRow220_checked
  · exact seedRow221_checked
  · exact seedRow222_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
