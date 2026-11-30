import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow215 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨215, by decide +kernel⟩

private theorem seedRow215_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow215 = true := by
  decide +kernel

private def seedRow216 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨216, by decide +kernel⟩

private theorem seedRow216_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow216 = true := by
  decide +kernel

private def seedRow217 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨217, by decide +kernel⟩

private theorem seedRow217_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow217 = true := by
  decide +kernel

private def seedRow218 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨218, by decide +kernel⟩

private theorem seedRow218_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow218 = true := by
  decide +kernel

private def seedRow219 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨219, by decide +kernel⟩

private theorem seedRow219_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow219 = true := by
  decide +kernel

theorem firstFarther_suffix_slice_046 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 215).take 5).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow215_checked
  · exact seedRow216_checked
  · exact seedRow217_checked
  · exact seedRow218_checked
  · exact seedRow219_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
