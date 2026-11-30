import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow188 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨188, by decide +kernel⟩

private theorem seedRow188_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow188 = true := by
  decide +kernel

private def seedRow189 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨189, by decide +kernel⟩

private theorem seedRow189_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow189 = true := by
  decide +kernel

private def seedRow190 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨190, by decide +kernel⟩

private theorem seedRow190_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow190 = true := by
  decide +kernel

private def seedRow191 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨191, by decide +kernel⟩

private theorem seedRow191_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow191 = true := by
  decide +kernel

private def seedRow192 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨192, by decide +kernel⟩

private theorem seedRow192_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow192 = true := by
  decide +kernel

private def seedRow193 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨193, by decide +kernel⟩

private theorem seedRow193_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow193).drop 0).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow193) = true := by
  decide +kernel

private theorem seedRow193_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow193).drop 3).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow193) = true := by
  decide +kernel

private theorem seedRow193_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow193).drop 6).take 10).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow193) = true := by
  decide +kernel

private theorem seedRow193_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow193 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow193).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow193) = true
  refine all_of_verified_fourth_slice seedRow193_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow193).drop 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow193) = true
  refine all_of_verified_fourth_slice seedRow193_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow193).drop 6).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow193) = true
  refine all_of_verified_fourth_slice seedRow193_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow193).drop 16).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow193) = true
  decide +kernel

theorem firstFarther_suffix_slice_042 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 188).take 6).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow188_checked
  · exact seedRow189_checked
  · exact seedRow190_checked
  · exact seedRow191_checked
  · exact seedRow192_checked
  · exact seedRow193_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
