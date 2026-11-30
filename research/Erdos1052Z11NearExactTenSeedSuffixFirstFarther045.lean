import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow214 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨214, by decide +kernel⟩

private theorem seedRow214_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow214).drop 0).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow214) = true := by
  decide +kernel

private theorem seedRow214_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow214).drop 3).take 2).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow214) = true := by
  decide +kernel

private theorem seedRow214_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow214).drop 5).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow214) = true := by
  decide +kernel

private theorem seedRow214_part3 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow214).drop 8).take 2).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow214) = true := by
  decide +kernel

private theorem seedRow214_part4 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow214).drop 10).take 1).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow214) = true := by
  decide +kernel

private theorem seedRow214_part5 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow214).drop 11).take 7).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow214) = true := by
  decide +kernel

private theorem seedRow214_part6 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow214).drop 18).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow214) = true := by
  decide +kernel

private theorem seedRow214_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow214 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow214).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow214) = true
  refine all_of_verified_fourth_slice seedRow214_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow214).drop 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow214) = true
  refine all_of_verified_fourth_slice seedRow214_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow214).drop 5).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow214) = true
  refine all_of_verified_fourth_slice seedRow214_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow214).drop 8).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow214) = true
  refine all_of_verified_fourth_slice seedRow214_part3 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow214).drop 10).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow214) = true
  refine all_of_verified_fourth_slice seedRow214_part4 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow214).drop 11).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow214) = true
  refine all_of_verified_fourth_slice seedRow214_part5 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow214).drop 18).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow214) = true
  refine all_of_verified_fourth_slice seedRow214_part6 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow214).drop 21).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow214) = true
  decide +kernel

theorem firstFarther_suffix_slice_045 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 214).take 1).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow214_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
