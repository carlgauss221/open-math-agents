import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow300 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨300, by decide +kernel⟩

private theorem seedRow300_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow300 = true := by
  decide +kernel

private def seedRow301 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨301, by decide +kernel⟩

private theorem seedRow301_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow301 = true := by
  decide +kernel

theorem firstFarther_suffix_slice_059 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 300).take 2).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow300_checked
  · exact seedRow301_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
