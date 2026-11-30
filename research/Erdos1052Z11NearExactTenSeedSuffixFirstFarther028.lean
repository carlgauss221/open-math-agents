import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow122 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨122, by decide +kernel⟩

private theorem seedRow122_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow122 = true := by
  decide +kernel

private def seedRow123 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨123, by decide +kernel⟩

private theorem seedRow123_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow123 = true := by
  decide +kernel

private def seedRow124 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨124, by decide +kernel⟩

private theorem seedRow124_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow124 = true := by
  decide +kernel

private def seedRow125 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨125, by decide +kernel⟩

private theorem seedRow125_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow125 = true := by
  decide +kernel

private def seedRow126 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨126, by decide +kernel⟩

private theorem seedRow126_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow126 = true := by
  decide +kernel

private def seedRow127 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨127, by decide +kernel⟩

private theorem seedRow127_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow127 = true := by
  decide +kernel

private def seedRow128 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨128, by decide +kernel⟩

private theorem seedRow128_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow128 = true := by
  decide +kernel

private def seedRow129 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨129, by decide +kernel⟩

private theorem seedRow129_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow129 = true := by
  decide +kernel

theorem firstFarther_suffix_slice_028 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 122).take 8).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow122_checked
  · exact seedRow123_checked
  · exact seedRow124_checked
  · exact seedRow125_checked
  · exact seedRow126_checked
  · exact seedRow127_checked
  · exact seedRow128_checked
  · exact seedRow129_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
