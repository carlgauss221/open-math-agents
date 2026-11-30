import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow7 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨7, by decide +kernel⟩

private theorem seedRow7_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow7 = true := by
  decide +kernel

private def seedRow8 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨8, by decide +kernel⟩

private theorem seedRow8_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow8 = true := by
  decide +kernel

private def seedRow9 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨9, by decide +kernel⟩

private theorem seedRow9_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow9 = true := by
  decide +kernel

private def seedRow10 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨10, by decide +kernel⟩

private theorem seedRow10_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow10 = true := by
  decide +kernel

private def seedRow11 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨11, by decide +kernel⟩

private theorem seedRow11_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow11 = true := by
  decide +kernel

private def seedRow12 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨12, by decide +kernel⟩

private theorem seedRow12_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow12 = true := by
  decide +kernel

private def seedRow13 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨13, by decide +kernel⟩

private theorem seedRow13_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow13 = true := by
  decide +kernel

private def seedRow14 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨14, by decide +kernel⟩

private theorem seedRow14_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow14 = true := by
  decide +kernel

private def seedRow15 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨15, by decide +kernel⟩

private theorem seedRow15_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow15 = true := by
  decide +kernel

theorem firstFarther_suffix_slice_002 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 7).take 9).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow7_checked
  · exact seedRow8_checked
  · exact seedRow9_checked
  · exact seedRow10_checked
  · exact seedRow11_checked
  · exact seedRow12_checked
  · exact seedRow13_checked
  · exact seedRow14_checked
  · exact seedRow15_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
