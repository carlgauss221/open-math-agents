import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow18 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨18, by decide +kernel⟩

private theorem seedRow18_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow18).drop 0).take 5).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow18) = true := by
  decide +kernel

private theorem seedRow18_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow18).drop 5).take 5).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow18) = true := by
  decide +kernel

private theorem seedRow18_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow18).drop 10).take 9).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow18) = true := by
  decide +kernel

private theorem seedRow18_part3 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow18).drop 19).take 1).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow18) = true := by
  decide +kernel

private theorem seedRow18_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow18 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow18).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow18) = true
  refine all_of_verified_fourth_slice seedRow18_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow18).drop 5).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow18) = true
  refine all_of_verified_fourth_slice seedRow18_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow18).drop 10).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow18) = true
  refine all_of_verified_fourth_slice seedRow18_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow18).drop 19).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow18) = true
  refine all_of_verified_fourth_slice seedRow18_part3 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow18).drop 20).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow18) = true
  decide +kernel

private def seedRow19 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨19, by decide +kernel⟩

private theorem seedRow19_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow19).drop 0).take 5).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow19) = true := by
  decide +kernel

private theorem seedRow19_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow19).drop 5).take 5).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow19) = true := by
  decide +kernel

private theorem seedRow19_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow19).drop 10).take 9).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow19) = true := by
  decide +kernel

private theorem seedRow19_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow19 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow19).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow19) = true
  refine all_of_verified_fourth_slice seedRow19_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow19).drop 5).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow19) = true
  refine all_of_verified_fourth_slice seedRow19_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow19).drop 10).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow19) = true
  refine all_of_verified_fourth_slice seedRow19_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow19).drop 19).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow19) = true
  decide +kernel

theorem firstFarther_suffix_slice_004 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 18).take 2).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow18_checked
  · exact seedRow19_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
