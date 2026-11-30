import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow186 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨186, by decide +kernel⟩

private theorem seedRow186_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow186).drop 0).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow186) = true := by
  decide +kernel

private theorem seedRow186_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow186).drop 3).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow186) = true := by
  decide +kernel

private theorem seedRow186_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow186).drop 6).take 6).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow186) = true := by
  decide +kernel

private theorem seedRow186_part3 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow186).drop 12).take 5).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow186) = true := by
  decide +kernel

private theorem seedRow186_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow186 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow186).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow186) = true
  refine all_of_verified_fourth_slice seedRow186_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow186).drop 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow186) = true
  refine all_of_verified_fourth_slice seedRow186_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow186).drop 6).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow186) = true
  refine all_of_verified_fourth_slice seedRow186_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow186).drop 12).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow186) = true
  refine all_of_verified_fourth_slice seedRow186_part3 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow186).drop 17).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow186) = true
  decide +kernel

private def seedRow187 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨187, by decide +kernel⟩

private theorem seedRow187_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow187).drop 0).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow187) = true := by
  decide +kernel

private theorem seedRow187_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow187).drop 3).take 2).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow187) = true := by
  decide +kernel

private theorem seedRow187_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow187).drop 5).take 8).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow187) = true := by
  decide +kernel

private theorem seedRow187_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow187 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow187).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow187) = true
  refine all_of_verified_fourth_slice seedRow187_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow187).drop 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow187) = true
  refine all_of_verified_fourth_slice seedRow187_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow187).drop 5).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow187) = true
  refine all_of_verified_fourth_slice seedRow187_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow187).drop 13).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow187) = true
  decide +kernel

theorem firstFarther_suffix_slice_041 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 186).take 2).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow186_checked
  · exact seedRow187_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
