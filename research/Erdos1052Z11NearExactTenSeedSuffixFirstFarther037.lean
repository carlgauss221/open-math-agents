import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow175 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨175, by decide +kernel⟩

private theorem seedRow175_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow175).drop 0).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow175) = true := by
  decide +kernel

private theorem seedRow175_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow175).drop 3).take 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow175) = true := by
  decide +kernel

private theorem seedRow175_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow175).drop 7).take 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow175) = true := by
  decide +kernel

private theorem seedRow175_part3 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow175).drop 11).take 8).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow175) = true := by
  decide +kernel

private theorem seedRow175_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow175 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow175).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow175) = true
  refine all_of_verified_fourth_slice seedRow175_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow175).drop 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow175) = true
  refine all_of_verified_fourth_slice seedRow175_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow175).drop 7).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow175) = true
  refine all_of_verified_fourth_slice seedRow175_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow175).drop 11).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow175) = true
  refine all_of_verified_fourth_slice seedRow175_part3 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow175).drop 19).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow175) = true
  decide +kernel

private def seedRow176 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨176, by decide +kernel⟩

private theorem seedRow176_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow176).drop 0).take 5).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow176) = true := by
  decide +kernel

private theorem seedRow176_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow176).drop 5).take 7).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow176) = true := by
  decide +kernel

private theorem seedRow176_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow176).drop 12).take 6).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow176) = true := by
  decide +kernel

private theorem seedRow176_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow176 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow176).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow176) = true
  refine all_of_verified_fourth_slice seedRow176_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow176).drop 5).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow176) = true
  refine all_of_verified_fourth_slice seedRow176_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow176).drop 12).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow176) = true
  refine all_of_verified_fourth_slice seedRow176_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow176).drop 18).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow176) = true
  decide +kernel

theorem firstFarther_suffix_slice_037 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 175).take 2).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow175_checked
  · exact seedRow176_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
