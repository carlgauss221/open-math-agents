import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow240 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨240, by decide +kernel⟩

private theorem seedRow240_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow240 = true := by
  decide +kernel

private def seedRow241 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨241, by decide +kernel⟩

private theorem seedRow241_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow241 = true := by
  decide +kernel

private def seedRow242 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨242, by decide +kernel⟩

private theorem seedRow242_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow242 = true := by
  decide +kernel

private def seedRow243 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨243, by decide +kernel⟩

private theorem seedRow243_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow243 = true := by
  decide +kernel

private def seedRow244 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨244, by decide +kernel⟩

private theorem seedRow244_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow244 = true := by
  decide +kernel

private def seedRow245 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨245, by decide +kernel⟩

private theorem seedRow245_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow245 = true := by
  decide +kernel

private def seedRow246 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨246, by decide +kernel⟩

private theorem seedRow246_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow246 = true := by
  decide +kernel

private def seedRow247 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨247, by decide +kernel⟩

private theorem seedRow247_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow247 = true := by
  decide +kernel

private def seedRow248 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨248, by decide +kernel⟩

private theorem seedRow248_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow248 = true := by
  decide +kernel

private def seedRow249 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨249, by decide +kernel⟩

private theorem seedRow249_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow249 = true := by
  decide +kernel

private def seedRow250 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨250, by decide +kernel⟩

private theorem seedRow250_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow250 = true := by
  decide +kernel

theorem firstNear_suffix_slice_052 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 240).take 11).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow240_checked
  · exact seedRow241_checked
  · exact seedRow242_checked
  · exact seedRow243_checked
  · exact seedRow244_checked
  · exact seedRow245_checked
  · exact seedRow246_checked
  · exact seedRow247_checked
  · exact seedRow248_checked
  · exact seedRow249_checked
  · exact seedRow250_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
