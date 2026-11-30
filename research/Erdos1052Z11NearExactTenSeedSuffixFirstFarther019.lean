import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow88 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨88, by decide +kernel⟩

private theorem seedRow88_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow88).drop 0).take 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow88) = true := by
  decide +kernel

private theorem seedRow88_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow88).drop 4).take 2).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow88) = true := by
  decide +kernel

private theorem seedRow88_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow88).drop 6).take 6).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow88) = true := by
  decide +kernel

private theorem seedRow88_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow88 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow88).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow88) = true
  refine all_of_verified_fourth_slice seedRow88_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow88).drop 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow88) = true
  refine all_of_verified_fourth_slice seedRow88_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow88).drop 6).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow88) = true
  refine all_of_verified_fourth_slice seedRow88_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow88).drop 12).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow88) = true
  decide +kernel

private def seedRow89 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨89, by decide +kernel⟩

private theorem seedRow89_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow89 = true := by
  decide +kernel

theorem firstFarther_suffix_slice_019 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 88).take 2).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow88_checked
  · exact seedRow89_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
