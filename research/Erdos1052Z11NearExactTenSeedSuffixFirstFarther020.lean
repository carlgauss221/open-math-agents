import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow90 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨90, by decide +kernel⟩

private theorem seedRow90_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow90).drop 0).take 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow90) = true := by
  decide +kernel

private theorem seedRow90_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow90).drop 4).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow90) = true := by
  decide +kernel

private theorem seedRow90_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow90).drop 7).take 7).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow90) = true := by
  decide +kernel

private theorem seedRow90_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow90 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow90).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow90) = true
  refine all_of_verified_fourth_slice seedRow90_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow90).drop 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow90) = true
  refine all_of_verified_fourth_slice seedRow90_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow90).drop 7).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow90) = true
  refine all_of_verified_fourth_slice seedRow90_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow90).drop 14).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow90) = true
  decide +kernel

private def seedRow91 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨91, by decide +kernel⟩

private theorem seedRow91_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow91).drop 0).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow91) = true := by
  decide +kernel

private theorem seedRow91_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow91).drop 3).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow91) = true := by
  decide +kernel

private theorem seedRow91_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow91).drop 6).take 5).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow91) = true := by
  decide +kernel

private theorem seedRow91_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow91 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow91).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow91) = true
  refine all_of_verified_fourth_slice seedRow91_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow91).drop 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow91) = true
  refine all_of_verified_fourth_slice seedRow91_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow91).drop 6).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow91) = true
  refine all_of_verified_fourth_slice seedRow91_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow91).drop 11).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow91) = true
  decide +kernel

theorem firstFarther_suffix_slice_020 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 90).take 2).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow90_checked
  · exact seedRow91_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
