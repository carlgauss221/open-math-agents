import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow130 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨130, by decide +kernel⟩

private theorem seedRow130_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow130 = true := by
  decide +kernel

private def seedRow131 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨131, by decide +kernel⟩

private theorem seedRow131_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow131 = true := by
  decide +kernel

private def seedRow132 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨132, by decide +kernel⟩

private theorem seedRow132_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow132 = true := by
  decide +kernel

private def seedRow133 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨133, by decide +kernel⟩

private theorem seedRow133_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow133 = true := by
  decide +kernel

private def seedRow134 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨134, by decide +kernel⟩

private theorem seedRow134_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow134 = true := by
  decide +kernel

private def seedRow135 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨135, by decide +kernel⟩

private theorem seedRow135_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow135 = true := by
  decide +kernel

private def seedRow136 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨136, by decide +kernel⟩

private theorem seedRow136_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow136 = true := by
  decide +kernel

private def seedRow137 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨137, by decide +kernel⟩

private theorem seedRow137_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow137 = true := by
  decide +kernel

private def seedRow138 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨138, by decide +kernel⟩

private theorem seedRow138_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow138 = true := by
  decide +kernel

private def seedRow139 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨139, by decide +kernel⟩

private theorem seedRow139_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow139 = true := by
  decide +kernel

private def seedRow140 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨140, by decide +kernel⟩

private theorem seedRow140_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow140 = true := by
  decide +kernel

private def seedRow141 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨141, by decide +kernel⟩

private theorem seedRow141_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow141 = true := by
  decide +kernel

private def seedRow142 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨142, by decide +kernel⟩

private theorem seedRow142_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow142 = true := by
  decide +kernel

private def seedRow143 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨143, by decide +kernel⟩

private theorem seedRow143_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow143 = true := by
  decide +kernel

private def seedRow144 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨144, by decide +kernel⟩

private theorem seedRow144_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow144 = true := by
  decide +kernel

theorem firstFarther_suffix_slice_029 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 130).take 15).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow130_checked
  · exact seedRow131_checked
  · exact seedRow132_checked
  · exact seedRow133_checked
  · exact seedRow134_checked
  · exact seedRow135_checked
  · exact seedRow136_checked
  · exact seedRow137_checked
  · exact seedRow138_checked
  · exact seedRow139_checked
  · exact seedRow140_checked
  · exact seedRow141_checked
  · exact seedRow142_checked
  · exact seedRow143_checked
  · exact seedRow144_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
