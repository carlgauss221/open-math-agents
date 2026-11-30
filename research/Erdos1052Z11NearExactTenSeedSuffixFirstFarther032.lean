import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow158 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨158, by decide +kernel⟩

private theorem seedRow158_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow158 = true := by
  decide +kernel

private def seedRow159 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨159, by decide +kernel⟩

private theorem seedRow159_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow159 = true := by
  decide +kernel

private def seedRow160 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨160, by decide +kernel⟩

private theorem seedRow160_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow160).drop 0).take 6).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow160) = true := by
  decide +kernel

private theorem seedRow160_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow160).drop 6).take 5).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow160) = true := by
  decide +kernel

private theorem seedRow160_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow160).drop 11).take 11).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow160) = true := by
  decide +kernel

private theorem seedRow160_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow160 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow160).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow160) = true
  refine all_of_verified_fourth_slice seedRow160_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow160).drop 6).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow160) = true
  refine all_of_verified_fourth_slice seedRow160_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow160).drop 11).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow160) = true
  refine all_of_verified_fourth_slice seedRow160_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow160).drop 22).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow160) = true
  decide +kernel

theorem firstFarther_suffix_slice_032 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 158).take 3).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow158_checked
  · exact seedRow159_checked
  · exact seedRow160_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
