import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow4 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨4, by decide +kernel⟩

private theorem seedRow4_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow4).drop 0).take 6).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow4) = true := by
  decide +kernel

private theorem seedRow4_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow4).drop 6).take 8).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow4) = true := by
  decide +kernel

private theorem seedRow4_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow4).drop 14).take 2).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow4) = true := by
  decide +kernel

private theorem seedRow4_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow4 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow4).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow4) = true
  refine all_of_verified_fourth_slice seedRow4_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow4).drop 6).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow4) = true
  refine all_of_verified_fourth_slice seedRow4_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow4).drop 14).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow4) = true
  refine all_of_verified_fourth_slice seedRow4_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow4).drop 16).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow4) = true
  decide +kernel

private def seedRow5 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨5, by decide +kernel⟩

private theorem seedRow5_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow5).drop 0).take 6).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow5) = true := by
  decide +kernel

private theorem seedRow5_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow5).drop 6).take 7).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow5) = true := by
  decide +kernel

private theorem seedRow5_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow5).drop 13).take 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow5) = true := by
  decide +kernel

private theorem seedRow5_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow5 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow5).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow5) = true
  refine all_of_verified_fourth_slice seedRow5_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow5).drop 6).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow5) = true
  refine all_of_verified_fourth_slice seedRow5_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow5).drop 13).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow5) = true
  refine all_of_verified_fourth_slice seedRow5_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow5).drop 17).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow5) = true
  decide +kernel

private def seedRow6 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨6, by decide +kernel⟩

private theorem seedRow6_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow6).drop 0).take 6).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow6) = true := by
  decide +kernel

private theorem seedRow6_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow6).drop 6).take 9).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow6) = true := by
  decide +kernel

private theorem seedRow6_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow6).drop 15).take 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow6) = true := by
  decide +kernel

private theorem seedRow6_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow6 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow6).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow6) = true
  refine all_of_verified_fourth_slice seedRow6_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow6).drop 6).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow6) = true
  refine all_of_verified_fourth_slice seedRow6_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow6).drop 15).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow6) = true
  refine all_of_verified_fourth_slice seedRow6_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow6).drop 19).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow6) = true
  decide +kernel

theorem firstFarther_suffix_slice_001 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 4).take 3).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow4_checked
  · exact seedRow5_checked
  · exact seedRow6_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
