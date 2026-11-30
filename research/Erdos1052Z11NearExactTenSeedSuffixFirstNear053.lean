import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow251 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨251, by decide +kernel⟩

private theorem seedRow251_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow251 = true := by
  decide +kernel

private def seedRow252 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨252, by decide +kernel⟩

private theorem seedRow252_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow252 = true := by
  decide +kernel

private def seedRow253 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨253, by decide +kernel⟩

private theorem seedRow253_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow253 = true := by
  decide +kernel

private def seedRow254 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨254, by decide +kernel⟩

private theorem seedRow254_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow254 = true := by
  decide +kernel

private def seedRow255 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨255, by decide +kernel⟩

private theorem seedRow255_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow255 = true := by
  decide +kernel

private def seedRow256 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨256, by decide +kernel⟩

private theorem seedRow256_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow256 = true := by
  decide +kernel

private def seedRow257 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨257, by decide +kernel⟩

private theorem seedRow257_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow257 = true := by
  decide +kernel

private def seedRow258 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨258, by decide +kernel⟩

private theorem seedRow258_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow258 = true := by
  decide +kernel

private def seedRow259 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨259, by decide +kernel⟩

private theorem seedRow259_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow259 = true := by
  decide +kernel

private def seedRow260 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨260, by decide +kernel⟩

private theorem seedRow260_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow260 = true := by
  decide +kernel

private def seedRow261 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨261, by decide +kernel⟩

private theorem seedRow261_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow261 = true := by
  decide +kernel

private def seedRow262 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨262, by decide +kernel⟩

private theorem seedRow262_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow262 = true := by
  decide +kernel

theorem firstNear_suffix_slice_053 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 251).take 12).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow251_checked
  · exact seedRow252_checked
  · exact seedRow253_checked
  · exact seedRow254_checked
  · exact seedRow255_checked
  · exact seedRow256_checked
  · exact seedRow257_checked
  · exact seedRow258_checked
  · exact seedRow259_checked
  · exact seedRow260_checked
  · exact seedRow261_checked
  · exact seedRow262_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
