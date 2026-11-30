import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow65 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨65, by decide +kernel⟩

private theorem seedRow65_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow65).drop 0).take 5).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow65) = true := by
  decide +kernel

private theorem seedRow65_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow65).drop 5).take 8).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow65) = true := by
  decide +kernel

private theorem seedRow65_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow65).drop 13).take 2).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow65) = true := by
  decide +kernel

private theorem seedRow65_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow65 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow65).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow65) = true
  refine all_of_verified_fourth_slice seedRow65_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow65).drop 5).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow65) = true
  refine all_of_verified_fourth_slice seedRow65_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow65).drop 13).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow65) = true
  refine all_of_verified_fourth_slice seedRow65_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow65).drop 15).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow65) = true
  decide +kernel

private def seedRow66 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨66, by decide +kernel⟩

private theorem seedRow66_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow66 = true := by
  decide +kernel

private def seedRow67 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨67, by decide +kernel⟩

private theorem seedRow67_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow67 = true := by
  decide +kernel

private def seedRow68 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨68, by decide +kernel⟩

private theorem seedRow68_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow68 = true := by
  decide +kernel

private def seedRow69 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨69, by decide +kernel⟩

private theorem seedRow69_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow69 = true := by
  decide +kernel

theorem firstFarther_suffix_slice_012 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 65).take 5).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow65_checked
  · exact seedRow66_checked
  · exact seedRow67_checked
  · exact seedRow68_checked
  · exact seedRow69_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
