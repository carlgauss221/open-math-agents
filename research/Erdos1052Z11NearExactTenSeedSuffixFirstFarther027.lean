import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow120 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨120, by decide +kernel⟩

private theorem seedRow120_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow120).drop 0).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow120) = true := by
  decide +kernel

private theorem seedRow120_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow120).drop 3).take 2).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow120) = true := by
  decide +kernel

private theorem seedRow120_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow120).drop 5).take 2).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow120) = true := by
  decide +kernel

private theorem seedRow120_part3 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow120).drop 7).take 7).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow120) = true := by
  decide +kernel

private theorem seedRow120_part4 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow120).drop 14).take 2).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow120) = true := by
  decide +kernel

private theorem seedRow120_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow120 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow120).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow120) = true
  refine all_of_verified_fourth_slice seedRow120_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow120).drop 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow120) = true
  refine all_of_verified_fourth_slice seedRow120_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow120).drop 5).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow120) = true
  refine all_of_verified_fourth_slice seedRow120_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow120).drop 7).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow120) = true
  refine all_of_verified_fourth_slice seedRow120_part3 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow120).drop 14).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow120) = true
  refine all_of_verified_fourth_slice seedRow120_part4 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow120).drop 16).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow120) = true
  decide +kernel

private def seedRow121 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨121, by decide +kernel⟩

private theorem seedRow121_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow121).drop 0).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow121) = true := by
  decide +kernel

private theorem seedRow121_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow121).drop 3).take 9).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow121) = true := by
  decide +kernel

private theorem seedRow121_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow121).drop 12).take 1).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow121) = true := by
  decide +kernel

private theorem seedRow121_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow121 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow121).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow121) = true
  refine all_of_verified_fourth_slice seedRow121_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow121).drop 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow121) = true
  refine all_of_verified_fourth_slice seedRow121_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow121).drop 12).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow121) = true
  refine all_of_verified_fourth_slice seedRow121_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow121).drop 13).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow121) = true
  decide +kernel

theorem firstFarther_suffix_slice_027 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 120).take 2).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow120_checked
  · exact seedRow121_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
