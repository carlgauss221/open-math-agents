import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow100 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨100, by decide +kernel⟩

private theorem seedRow100_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow100).drop 0).take 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow100) = true := by
  decide +kernel

private theorem seedRow100_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow100).drop 4).take 5).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow100) = true := by
  decide +kernel

private theorem seedRow100_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow100).drop 9).take 8).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow100) = true := by
  decide +kernel

private theorem seedRow100_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow100 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow100).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow100) = true
  refine all_of_verified_fourth_slice seedRow100_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow100).drop 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow100) = true
  refine all_of_verified_fourth_slice seedRow100_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow100).drop 9).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow100) = true
  refine all_of_verified_fourth_slice seedRow100_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow100).drop 17).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow100) = true
  decide +kernel

private def seedRow101 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨101, by decide +kernel⟩

private theorem seedRow101_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow101).drop 0).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow101) = true := by
  decide +kernel

private theorem seedRow101_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow101).drop 3).take 7).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow101) = true := by
  decide +kernel

private theorem seedRow101_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow101).drop 10).take 5).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow101) = true := by
  decide +kernel

private theorem seedRow101_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow101 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow101).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow101) = true
  refine all_of_verified_fourth_slice seedRow101_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow101).drop 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow101) = true
  refine all_of_verified_fourth_slice seedRow101_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow101).drop 10).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow101) = true
  refine all_of_verified_fourth_slice seedRow101_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow101).drop 15).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow101) = true
  decide +kernel

private def seedRow102 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨102, by decide +kernel⟩

private theorem seedRow102_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow102 = true := by
  decide +kernel

theorem firstFarther_suffix_slice_023 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 100).take 3).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow100_checked
  · exact seedRow101_checked
  · exact seedRow102_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
