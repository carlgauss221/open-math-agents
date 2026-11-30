import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow145 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨145, by decide +kernel⟩

private theorem seedRow145_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow145 = true := by
  decide +kernel

private def seedRow146 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨146, by decide +kernel⟩

private theorem seedRow146_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow146 = true := by
  decide +kernel

private def seedRow147 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨147, by decide +kernel⟩

private theorem seedRow147_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow147 = true := by
  decide +kernel

private def seedRow148 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨148, by decide +kernel⟩

private theorem seedRow148_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow148 = true := by
  decide +kernel

private def seedRow149 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨149, by decide +kernel⟩

private theorem seedRow149_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow149 = true := by
  decide +kernel

private def seedRow150 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨150, by decide +kernel⟩

private theorem seedRow150_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow150 = true := by
  decide +kernel

theorem firstFarther_suffix_slice_030 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 145).take 6).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow145_checked
  · exact seedRow146_checked
  · exact seedRow147_checked
  · exact seedRow148_checked
  · exact seedRow149_checked
  · exact seedRow150_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
