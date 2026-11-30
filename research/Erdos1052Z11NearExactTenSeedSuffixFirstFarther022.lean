import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow98 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨98, by decide +kernel⟩

private theorem seedRow98_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow98).drop 0).take 2).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow98) = true := by
  decide +kernel

private theorem seedRow98_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow98).drop 2).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow98) = true := by
  decide +kernel

private theorem seedRow98_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow98).drop 5).take 5).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow98) = true := by
  decide +kernel

private theorem seedRow98_part3 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow98).drop 10).take 6).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow98) = true := by
  decide +kernel

private theorem seedRow98_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow98 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow98).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow98) = true
  refine all_of_verified_fourth_slice seedRow98_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow98).drop 2).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow98) = true
  refine all_of_verified_fourth_slice seedRow98_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow98).drop 5).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow98) = true
  refine all_of_verified_fourth_slice seedRow98_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow98).drop 10).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow98) = true
  refine all_of_verified_fourth_slice seedRow98_part3 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow98).drop 16).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow98) = true
  decide +kernel

private def seedRow99 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨99, by decide +kernel⟩

private theorem seedRow99_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow99).drop 0).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow99) = true := by
  decide +kernel

private theorem seedRow99_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow99).drop 3).take 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow99) = true := by
  decide +kernel

private theorem seedRow99_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow99).drop 7).take 11).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow99) = true := by
  decide +kernel

private theorem seedRow99_part3 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow99).drop 18).take 1).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow99) = true := by
  decide +kernel

private theorem seedRow99_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow99 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow99).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow99) = true
  refine all_of_verified_fourth_slice seedRow99_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow99).drop 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow99) = true
  refine all_of_verified_fourth_slice seedRow99_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow99).drop 7).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow99) = true
  refine all_of_verified_fourth_slice seedRow99_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow99).drop 18).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow99) = true
  refine all_of_verified_fourth_slice seedRow99_part3 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow99).drop 19).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow99) = true
  decide +kernel

theorem firstFarther_suffix_slice_022 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 98).take 2).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow98_checked
  · exact seedRow99_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
