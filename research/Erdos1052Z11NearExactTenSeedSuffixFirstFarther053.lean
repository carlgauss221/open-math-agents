import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow257 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨257, by decide +kernel⟩

private theorem seedRow257_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow257).drop 0).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow257) = true := by
  decide +kernel

private theorem seedRow257_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow257).drop 3).take 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow257) = true := by
  decide +kernel

private theorem seedRow257_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow257).drop 7).take 7).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow257) = true := by
  decide +kernel

private theorem seedRow257_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow257 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow257).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow257) = true
  refine all_of_verified_fourth_slice seedRow257_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow257).drop 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow257) = true
  refine all_of_verified_fourth_slice seedRow257_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow257).drop 7).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow257) = true
  refine all_of_verified_fourth_slice seedRow257_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow257).drop 14).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow257) = true
  decide +kernel

private def seedRow258 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨258, by decide +kernel⟩

private theorem seedRow258_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow258).drop 0).take 5).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow258) = true := by
  decide +kernel

private theorem seedRow258_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow258).drop 5).take 7).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow258) = true := by
  decide +kernel

private theorem seedRow258_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow258).drop 12).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow258) = true := by
  decide +kernel

private theorem seedRow258_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow258 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow258).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow258) = true
  refine all_of_verified_fourth_slice seedRow258_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow258).drop 5).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow258) = true
  refine all_of_verified_fourth_slice seedRow258_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow258).drop 12).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow258) = true
  refine all_of_verified_fourth_slice seedRow258_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow258).drop 15).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow258) = true
  decide +kernel

theorem firstFarther_suffix_slice_053 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 257).take 2).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow257_checked
  · exact seedRow258_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
