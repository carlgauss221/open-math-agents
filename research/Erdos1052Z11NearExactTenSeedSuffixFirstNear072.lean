import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow346 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨346, by decide +kernel⟩

private theorem seedRow346_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow346 = true := by
  decide +kernel

private def seedRow347 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨347, by decide +kernel⟩

private theorem seedRow347_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow347 = true := by
  decide +kernel

private def seedRow348 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨348, by decide +kernel⟩

private theorem seedRow348_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow348 = true := by
  decide +kernel

private def seedRow349 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨349, by decide +kernel⟩

private theorem seedRow349_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow349 = true := by
  decide +kernel

private def seedRow350 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨350, by decide +kernel⟩

private theorem seedRow350_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow350 = true := by
  decide +kernel

private def seedRow351 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨351, by decide +kernel⟩

private theorem seedRow351_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow351 = true := by
  decide +kernel

private def seedRow352 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨352, by decide +kernel⟩

private theorem seedRow352_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow352 = true := by
  decide +kernel

private def seedRow353 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨353, by decide +kernel⟩

private theorem seedRow353_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow353 = true := by
  decide +kernel

theorem firstNear_suffix_slice_072 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 346).take 8).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow346_checked
  · exact seedRow347_checked
  · exact seedRow348_checked
  · exact seedRow349_checked
  · exact seedRow350_checked
  · exact seedRow351_checked
  · exact seedRow352_checked
  · exact seedRow353_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
