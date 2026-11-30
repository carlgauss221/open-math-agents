import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow170 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨170, by decide +kernel⟩

private theorem seedRow170_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow170).drop 0).take 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow170) = true := by
  decide +kernel

private theorem seedRow170_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow170).drop 4).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow170) = true := by
  decide +kernel

private theorem seedRow170_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow170).drop 7).take 9).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow170) = true := by
  decide +kernel

private theorem seedRow170_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow170 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow170).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow170) = true
  refine all_of_verified_fourth_slice seedRow170_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow170).drop 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow170) = true
  refine all_of_verified_fourth_slice seedRow170_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow170).drop 7).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow170) = true
  refine all_of_verified_fourth_slice seedRow170_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow170).drop 16).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow170) = true
  decide +kernel

private def seedRow171 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨171, by decide +kernel⟩

private theorem seedRow171_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow171 = true := by
  decide +kernel

theorem firstFarther_suffix_slice_034 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 170).take 2).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow170_checked
  · exact seedRow171_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
