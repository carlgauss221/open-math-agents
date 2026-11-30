import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow255 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨255, by decide +kernel⟩

private theorem seedRow255_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow255).drop 0).take 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow255) = true := by
  decide +kernel

private theorem seedRow255_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow255).drop 4).take 6).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow255) = true := by
  decide +kernel

private theorem seedRow255_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow255).drop 10).take 8).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow255) = true := by
  decide +kernel

private theorem seedRow255_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow255 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow255).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow255) = true
  refine all_of_verified_fourth_slice seedRow255_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow255).drop 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow255) = true
  refine all_of_verified_fourth_slice seedRow255_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow255).drop 10).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow255) = true
  refine all_of_verified_fourth_slice seedRow255_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow255).drop 18).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow255) = true
  decide +kernel

private def seedRow256 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨256, by decide +kernel⟩

private theorem seedRow256_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow256).drop 0).take 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow256) = true := by
  decide +kernel

private theorem seedRow256_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow256).drop 4).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow256) = true := by
  decide +kernel

private theorem seedRow256_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow256).drop 7).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow256) = true := by
  decide +kernel

private theorem seedRow256_part3 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow256).drop 10).take 8).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow256) = true := by
  decide +kernel

private theorem seedRow256_part4 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow256).drop 18).take 2).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow256) = true := by
  decide +kernel

private theorem seedRow256_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow256 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow256).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow256) = true
  refine all_of_verified_fourth_slice seedRow256_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow256).drop 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow256) = true
  refine all_of_verified_fourth_slice seedRow256_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow256).drop 7).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow256) = true
  refine all_of_verified_fourth_slice seedRow256_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow256).drop 10).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow256) = true
  refine all_of_verified_fourth_slice seedRow256_part3 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow256).drop 18).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow256) = true
  refine all_of_verified_fourth_slice seedRow256_part4 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow256).drop 20).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow256) = true
  decide +kernel

theorem firstFarther_suffix_slice_052 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 255).take 2).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow255_checked
  · exact seedRow256_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
