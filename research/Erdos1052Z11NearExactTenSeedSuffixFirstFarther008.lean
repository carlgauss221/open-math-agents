import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow30 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨30, by decide +kernel⟩

private theorem seedRow30_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow30).drop 0).take 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow30) = true := by
  decide +kernel

private theorem seedRow30_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow30).drop 4).take 10).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow30) = true := by
  decide +kernel

private theorem seedRow30_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow30 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow30).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow30) = true
  refine all_of_verified_fourth_slice seedRow30_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow30).drop 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow30) = true
  refine all_of_verified_fourth_slice seedRow30_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow30).drop 14).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow30) = true
  decide +kernel

private def seedRow31 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨31, by decide +kernel⟩

private theorem seedRow31_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow31 = true := by
  decide +kernel

private def seedRow32 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨32, by decide +kernel⟩

private theorem seedRow32_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow32 = true := by
  decide +kernel

private def seedRow33 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨33, by decide +kernel⟩

private theorem seedRow33_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow33 = true := by
  decide +kernel

private def seedRow34 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨34, by decide +kernel⟩

private theorem seedRow34_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow34 = true := by
  decide +kernel

private def seedRow35 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨35, by decide +kernel⟩

private theorem seedRow35_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow35 = true := by
  decide +kernel

private def seedRow36 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨36, by decide +kernel⟩

private theorem seedRow36_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow36 = true := by
  decide +kernel

theorem firstFarther_suffix_slice_008 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 30).take 7).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow30_checked
  · exact seedRow31_checked
  · exact seedRow32_checked
  · exact seedRow33_checked
  · exact seedRow34_checked
  · exact seedRow35_checked
  · exact seedRow36_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
