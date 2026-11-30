import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow281 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨281, by decide +kernel⟩

private theorem seedRow281_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow281).drop 0).take 1).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow281) = true := by
  decide +kernel

private theorem seedRow281_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow281).drop 1).take 1).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow281) = true := by
  decide +kernel

private theorem seedRow281_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow281).drop 2).take 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow281) = true := by
  decide +kernel

private theorem seedRow281_part3 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow281).drop 6).take 6).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow281) = true := by
  decide +kernel

private theorem seedRow281_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow281 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow281).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow281) = true
  refine all_of_verified_fourth_slice seedRow281_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow281).drop 1).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow281) = true
  refine all_of_verified_fourth_slice seedRow281_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow281).drop 2).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow281) = true
  refine all_of_verified_fourth_slice seedRow281_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow281).drop 6).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow281) = true
  refine all_of_verified_fourth_slice seedRow281_part3 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow281).drop 12).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow281) = true
  decide +kernel

private def seedRow282 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨282, by decide +kernel⟩

private theorem seedRow282_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow282 = true := by
  decide +kernel

private def seedRow283 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨283, by decide +kernel⟩

private theorem seedRow283_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow283 = true := by
  decide +kernel

private def seedRow284 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨284, by decide +kernel⟩

private theorem seedRow284_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow284 = true := by
  decide +kernel

private def seedRow285 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨285, by decide +kernel⟩

private theorem seedRow285_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow285 = true := by
  decide +kernel

theorem firstFarther_suffix_slice_057 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 281).take 5).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow281_checked
  · exact seedRow282_checked
  · exact seedRow283_checked
  · exact seedRow284_checked
  · exact seedRow285_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
