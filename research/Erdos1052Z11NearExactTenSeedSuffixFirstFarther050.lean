import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow238 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨238, by decide +kernel⟩

private theorem seedRow238_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow238 = true := by
  decide +kernel

private def seedRow239 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨239, by decide +kernel⟩

private theorem seedRow239_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow239 = true := by
  decide +kernel

private def seedRow240 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨240, by decide +kernel⟩

private theorem seedRow240_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow240 = true := by
  decide +kernel

private def seedRow241 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨241, by decide +kernel⟩

private theorem seedRow241_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow241 = true := by
  decide +kernel

private def seedRow242 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨242, by decide +kernel⟩

private theorem seedRow242_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow242 = true := by
  decide +kernel

private def seedRow243 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨243, by decide +kernel⟩

private theorem seedRow243_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow243 = true := by
  decide +kernel

private def seedRow244 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨244, by decide +kernel⟩

private theorem seedRow244_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow244 = true := by
  decide +kernel

private def seedRow245 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨245, by decide +kernel⟩

private theorem seedRow245_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow245 = true := by
  decide +kernel

private def seedRow246 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨246, by decide +kernel⟩

private theorem seedRow246_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow246 = true := by
  decide +kernel

private def seedRow247 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨247, by decide +kernel⟩

private theorem seedRow247_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow247 = true := by
  decide +kernel

private def seedRow248 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨248, by decide +kernel⟩

private theorem seedRow248_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow248 = true := by
  decide +kernel

private def seedRow249 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨249, by decide +kernel⟩

private theorem seedRow249_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow249 = true := by
  decide +kernel

private def seedRow250 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨250, by decide +kernel⟩

private theorem seedRow250_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow250 = true := by
  decide +kernel

private def seedRow251 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨251, by decide +kernel⟩

private theorem seedRow251_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow251 = true := by
  decide +kernel

private def seedRow252 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨252, by decide +kernel⟩

private theorem seedRow252_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow252 = true := by
  decide +kernel

private def seedRow253 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨253, by decide +kernel⟩

private theorem seedRow253_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow253 = true := by
  decide +kernel

theorem firstFarther_suffix_slice_050 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 238).take 16).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow238_checked
  · exact seedRow239_checked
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
  · exact seedRow251_checked
  · exact seedRow252_checked
  · exact seedRow253_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
