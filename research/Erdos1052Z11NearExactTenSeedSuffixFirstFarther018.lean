import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow87 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨87, by decide +kernel⟩

private theorem seedRow87_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow87).drop 0).take 2).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow87) = true := by
  decide +kernel

private theorem seedRow87_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow87).drop 2).take 2).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow87) = true := by
  decide +kernel

private theorem seedRow87_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow87).drop 4).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow87) = true := by
  decide +kernel

private theorem seedRow87_part3 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow87).drop 7).take 6).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow87) = true := by
  decide +kernel

private theorem seedRow87_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow87 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow87).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow87) = true
  refine all_of_verified_fourth_slice seedRow87_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow87).drop 2).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow87) = true
  refine all_of_verified_fourth_slice seedRow87_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow87).drop 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow87) = true
  refine all_of_verified_fourth_slice seedRow87_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow87).drop 7).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow87) = true
  refine all_of_verified_fourth_slice seedRow87_part3 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow87).drop 13).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow87) = true
  decide +kernel

theorem firstFarther_suffix_slice_018 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 87).take 1).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow87_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
