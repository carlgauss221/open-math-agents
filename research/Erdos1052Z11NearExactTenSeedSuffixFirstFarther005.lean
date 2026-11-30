import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow20 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨20, by decide +kernel⟩

private theorem seedRow20_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow20).drop 0).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow20) = true := by
  decide +kernel

private theorem seedRow20_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow20).drop 3).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow20) = true := by
  decide +kernel

private theorem seedRow20_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow20).drop 6).take 6).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow20) = true := by
  decide +kernel

private theorem seedRow20_part3 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow20).drop 12).take 8).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow20) = true := by
  decide +kernel

private theorem seedRow20_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow20 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow20).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow20) = true
  refine all_of_verified_fourth_slice seedRow20_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow20).drop 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow20) = true
  refine all_of_verified_fourth_slice seedRow20_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow20).drop 6).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow20) = true
  refine all_of_verified_fourth_slice seedRow20_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow20).drop 12).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow20) = true
  refine all_of_verified_fourth_slice seedRow20_part3 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow20).drop 20).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow20) = true
  decide +kernel

private def seedRow21 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨21, by decide +kernel⟩

private theorem seedRow21_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow21).drop 0).take 7).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow21) = true := by
  decide +kernel

private theorem seedRow21_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow21).drop 7).take 7).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow21) = true := by
  decide +kernel

private theorem seedRow21_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow21).drop 14).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow21) = true := by
  decide +kernel

private theorem seedRow21_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow21 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow21).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow21) = true
  refine all_of_verified_fourth_slice seedRow21_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow21).drop 7).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow21) = true
  refine all_of_verified_fourth_slice seedRow21_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow21).drop 14).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow21) = true
  refine all_of_verified_fourth_slice seedRow21_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow21).drop 17).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow21) = true
  decide +kernel

theorem firstFarther_suffix_slice_005 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 20).take 2).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow20_checked
  · exact seedRow21_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
