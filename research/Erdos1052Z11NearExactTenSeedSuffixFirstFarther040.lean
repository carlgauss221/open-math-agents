import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow185 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨185, by decide +kernel⟩

private theorem seedRow185_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow185).drop 0).take 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow185) = true := by
  decide +kernel

private theorem seedRow185_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow185).drop 4).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow185) = true := by
  decide +kernel

private theorem seedRow185_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow185).drop 7).take 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow185) = true := by
  decide +kernel

private theorem seedRow185_part3 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow185).drop 11).take 5).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow185) = true := by
  decide +kernel

private theorem seedRow185_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow185 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow185).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow185) = true
  refine all_of_verified_fourth_slice seedRow185_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow185).drop 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow185) = true
  refine all_of_verified_fourth_slice seedRow185_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow185).drop 7).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow185) = true
  refine all_of_verified_fourth_slice seedRow185_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow185).drop 11).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow185) = true
  refine all_of_verified_fourth_slice seedRow185_part3 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow185).drop 16).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow185) = true
  decide +kernel

theorem firstFarther_suffix_slice_040 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 185).take 1).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow185_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
