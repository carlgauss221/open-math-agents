import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow85 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨85, by decide +kernel⟩

private theorem seedRow85_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow85).drop 0).take 2).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow85) = true := by
  decide +kernel

private theorem seedRow85_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow85).drop 2).take 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow85) = true := by
  decide +kernel

private theorem seedRow85_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow85).drop 6).take 9).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow85) = true := by
  decide +kernel

private theorem seedRow85_part3 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow85).drop 15).take 2).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow85) = true := by
  decide +kernel

private theorem seedRow85_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow85 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow85).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow85) = true
  refine all_of_verified_fourth_slice seedRow85_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow85).drop 2).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow85) = true
  refine all_of_verified_fourth_slice seedRow85_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow85).drop 6).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow85) = true
  refine all_of_verified_fourth_slice seedRow85_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow85).drop 15).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow85) = true
  refine all_of_verified_fourth_slice seedRow85_part3 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow85).drop 17).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow85) = true
  decide +kernel

private def seedRow86 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨86, by decide +kernel⟩

private theorem seedRow86_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow86).drop 0).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow86) = true := by
  decide +kernel

private theorem seedRow86_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow86).drop 3).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow86) = true := by
  decide +kernel

private theorem seedRow86_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow86).drop 6).take 8).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow86) = true := by
  decide +kernel

private theorem seedRow86_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow86 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow86).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow86) = true
  refine all_of_verified_fourth_slice seedRow86_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow86).drop 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow86) = true
  refine all_of_verified_fourth_slice seedRow86_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow86).drop 6).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow86) = true
  refine all_of_verified_fourth_slice seedRow86_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow86).drop 14).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow86) = true
  decide +kernel

theorem firstFarther_suffix_slice_017 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 85).take 2).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow85_checked
  · exact seedRow86_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
