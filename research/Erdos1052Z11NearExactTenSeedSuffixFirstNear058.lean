import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow286 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨286, by decide +kernel⟩

private theorem seedRow286_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow286 = true := by
  decide +kernel

private def seedRow287 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨287, by decide +kernel⟩

private theorem seedRow287_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow287 = true := by
  decide +kernel

private def seedRow288 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨288, by decide +kernel⟩

private theorem seedRow288_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow288 = true := by
  decide +kernel

private def seedRow289 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨289, by decide +kernel⟩

private theorem seedRow289_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow289 = true := by
  decide +kernel

private def seedRow290 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨290, by decide +kernel⟩

private theorem seedRow290_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow290 = true := by
  decide +kernel

private def seedRow291 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨291, by decide +kernel⟩

private theorem seedRow291_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow291 = true := by
  decide +kernel

private def seedRow292 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨292, by decide +kernel⟩

private theorem seedRow292_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow292 = true := by
  decide +kernel

private def seedRow293 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨293, by decide +kernel⟩

private theorem seedRow293_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow293 = true := by
  decide +kernel

theorem firstNear_suffix_slice_058 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 286).take 8).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow286_checked
  · exact seedRow287_checked
  · exact seedRow288_checked
  · exact seedRow289_checked
  · exact seedRow290_checked
  · exact seedRow291_checked
  · exact seedRow292_checked
  · exact seedRow293_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
