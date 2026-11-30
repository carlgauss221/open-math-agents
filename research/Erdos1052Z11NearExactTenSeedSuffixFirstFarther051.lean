import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow254 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨254, by decide +kernel⟩

private theorem seedRow254_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow254).drop 0).take 1).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow254) = true := by
  decide +kernel

private theorem seedRow254_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow254).drop 1).take 2).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow254) = true := by
  decide +kernel

private theorem seedRow254_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow254).drop 3).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow254) = true := by
  decide +kernel

private theorem seedRow254_part3 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow254).drop 6).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow254) = true := by
  decide +kernel

private theorem seedRow254_part4 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow254).drop 9).take 9).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow254) = true := by
  decide +kernel

private theorem seedRow254_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow254 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow254).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow254) = true
  refine all_of_verified_fourth_slice seedRow254_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow254).drop 1).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow254) = true
  refine all_of_verified_fourth_slice seedRow254_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow254).drop 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow254) = true
  refine all_of_verified_fourth_slice seedRow254_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow254).drop 6).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow254) = true
  refine all_of_verified_fourth_slice seedRow254_part3 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow254).drop 9).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow254) = true
  refine all_of_verified_fourth_slice seedRow254_part4 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow254).drop 18).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow254) = true
  decide +kernel

theorem firstFarther_suffix_slice_051 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 254).take 1).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow254_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
