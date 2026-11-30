import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow172 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨172, by decide +kernel⟩

private theorem seedRow172_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow172).drop 0).take 2).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow172) = true := by
  decide +kernel

private theorem seedRow172_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow172).drop 2).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow172) = true := by
  decide +kernel

private theorem seedRow172_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow172).drop 5).take 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow172) = true := by
  decide +kernel

private theorem seedRow172_part3 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow172).drop 9).take 6).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow172) = true := by
  decide +kernel

private theorem seedRow172_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow172 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow172).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow172) = true
  refine all_of_verified_fourth_slice seedRow172_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow172).drop 2).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow172) = true
  refine all_of_verified_fourth_slice seedRow172_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow172).drop 5).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow172) = true
  refine all_of_verified_fourth_slice seedRow172_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow172).drop 9).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow172) = true
  refine all_of_verified_fourth_slice seedRow172_part3 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow172).drop 15).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow172) = true
  decide +kernel

private def seedRow173 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨173, by decide +kernel⟩

private theorem seedRow173_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow173).drop 0).take 6).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow173) = true := by
  decide +kernel

private theorem seedRow173_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow173).drop 6).take 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow173) = true := by
  decide +kernel

private theorem seedRow173_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow173).drop 10).take 10).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow173) = true := by
  decide +kernel

private theorem seedRow173_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow173 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow173).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow173) = true
  refine all_of_verified_fourth_slice seedRow173_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow173).drop 6).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow173) = true
  refine all_of_verified_fourth_slice seedRow173_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow173).drop 10).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow173) = true
  refine all_of_verified_fourth_slice seedRow173_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow173).drop 20).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow173) = true
  decide +kernel

theorem firstFarther_suffix_slice_035 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 172).take 2).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow172_checked
  · exact seedRow173_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
