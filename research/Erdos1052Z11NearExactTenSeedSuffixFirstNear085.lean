import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow424 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨424, by decide +kernel⟩

private theorem seedRow424_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow424 = true := by
  decide +kernel

private def seedRow425 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨425, by decide +kernel⟩

private theorem seedRow425_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow425 = true := by
  decide +kernel

private def seedRow426 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨426, by decide +kernel⟩

private theorem seedRow426_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow426 = true := by
  decide +kernel

private def seedRow427 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨427, by decide +kernel⟩

private theorem seedRow427_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow427 = true := by
  decide +kernel

private def seedRow428 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨428, by decide +kernel⟩

private theorem seedRow428_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow428 = true := by
  decide +kernel

private def seedRow429 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨429, by decide +kernel⟩

private theorem seedRow429_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow429 = true := by
  decide +kernel

private def seedRow430 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨430, by decide +kernel⟩

private theorem seedRow430_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow430 = true := by
  decide +kernel

private def seedRow431 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨431, by decide +kernel⟩

private theorem seedRow431_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow431 = true := by
  decide +kernel

private def seedRow432 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨432, by decide +kernel⟩

private theorem seedRow432_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow432 = true := by
  decide +kernel

theorem firstNear_suffix_slice_085 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 424).take 9).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow424_checked
  · exact seedRow425_checked
  · exact seedRow426_checked
  · exact seedRow427_checked
  · exact seedRow428_checked
  · exact seedRow429_checked
  · exact seedRow430_checked
  · exact seedRow431_checked
  · exact seedRow432_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
