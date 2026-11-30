import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow230 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨230, by decide +kernel⟩

private theorem seedRow230_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow230 = true := by
  decide +kernel

private def seedRow231 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨231, by decide +kernel⟩

private theorem seedRow231_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow231 = true := by
  decide +kernel

private def seedRow232 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨232, by decide +kernel⟩

private theorem seedRow232_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow232 = true := by
  decide +kernel

private def seedRow233 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨233, by decide +kernel⟩

private theorem seedRow233_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow233 = true := by
  decide +kernel

private def seedRow234 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨234, by decide +kernel⟩

private theorem seedRow234_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow234).drop 0).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow234) = true := by
  decide +kernel

private theorem seedRow234_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow234).drop 3).take 9).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow234) = true := by
  decide +kernel

private theorem seedRow234_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow234).drop 12).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow234) = true := by
  decide +kernel

private theorem seedRow234_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow234 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow234).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow234) = true
  refine all_of_verified_fourth_slice seedRow234_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow234).drop 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow234) = true
  refine all_of_verified_fourth_slice seedRow234_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow234).drop 12).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow234) = true
  refine all_of_verified_fourth_slice seedRow234_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow234).drop 15).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow234) = true
  decide +kernel

private def seedRow235 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨235, by decide +kernel⟩

private theorem seedRow235_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow235 = true := by
  decide +kernel

private def seedRow236 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨236, by decide +kernel⟩

private theorem seedRow236_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow236 = true := by
  decide +kernel

private def seedRow237 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨237, by decide +kernel⟩

private theorem seedRow237_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow237 = true := by
  decide +kernel

theorem firstFarther_suffix_slice_049 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 230).take 8).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow230_checked
  · exact seedRow231_checked
  · exact seedRow232_checked
  · exact seedRow233_checked
  · exact seedRow234_checked
  · exact seedRow235_checked
  · exact seedRow236_checked
  · exact seedRow237_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
