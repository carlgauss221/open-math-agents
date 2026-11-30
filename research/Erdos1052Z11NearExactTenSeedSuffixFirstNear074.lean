import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow357 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨357, by decide +kernel⟩

private theorem seedRow357_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow357 = true := by
  decide +kernel

private def seedRow358 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨358, by decide +kernel⟩

private theorem seedRow358_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow358 = true := by
  decide +kernel

private def seedRow359 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨359, by decide +kernel⟩

private theorem seedRow359_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow359 = true := by
  decide +kernel

private def seedRow360 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨360, by decide +kernel⟩

private theorem seedRow360_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow360 = true := by
  decide +kernel

private def seedRow361 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨361, by decide +kernel⟩

private theorem seedRow361_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow361 = true := by
  decide +kernel

private def seedRow362 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨362, by decide +kernel⟩

private theorem seedRow362_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow362 = true := by
  decide +kernel

private def seedRow363 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨363, by decide +kernel⟩

private theorem seedRow363_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow363 = true := by
  decide +kernel

theorem firstNear_suffix_slice_074 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 357).take 7).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow357_checked
  · exact seedRow358_checked
  · exact seedRow359_checked
  · exact seedRow360_checked
  · exact seedRow361_checked
  · exact seedRow362_checked
  · exact seedRow363_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
