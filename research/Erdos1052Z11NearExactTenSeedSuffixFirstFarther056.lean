import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow271 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨271, by decide +kernel⟩

private theorem seedRow271_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow271 = true := by
  decide +kernel

private def seedRow272 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨272, by decide +kernel⟩

private theorem seedRow272_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow272 = true := by
  decide +kernel

private def seedRow273 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨273, by decide +kernel⟩

private theorem seedRow273_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow273 = true := by
  decide +kernel

private def seedRow274 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨274, by decide +kernel⟩

private theorem seedRow274_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow274 = true := by
  decide +kernel

private def seedRow275 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨275, by decide +kernel⟩

private theorem seedRow275_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow275 = true := by
  decide +kernel

private def seedRow276 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨276, by decide +kernel⟩

private theorem seedRow276_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow276 = true := by
  decide +kernel

private def seedRow277 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨277, by decide +kernel⟩

private theorem seedRow277_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow277 = true := by
  decide +kernel

private def seedRow278 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨278, by decide +kernel⟩

private theorem seedRow278_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow278 = true := by
  decide +kernel

private def seedRow279 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨279, by decide +kernel⟩

private theorem seedRow279_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow279 = true := by
  decide +kernel

private def seedRow280 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨280, by decide +kernel⟩

private theorem seedRow280_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow280).drop 0).take 2).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow280) = true := by
  decide +kernel

private theorem seedRow280_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow280).drop 2).take 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow280) = true := by
  decide +kernel

private theorem seedRow280_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow280).drop 6).take 6).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow280) = true := by
  decide +kernel

private theorem seedRow280_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow280 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow280).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow280) = true
  refine all_of_verified_fourth_slice seedRow280_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow280).drop 2).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow280) = true
  refine all_of_verified_fourth_slice seedRow280_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow280).drop 6).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow280) = true
  refine all_of_verified_fourth_slice seedRow280_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow280).drop 12).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow280) = true
  decide +kernel

theorem firstFarther_suffix_slice_056 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 271).take 10).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow271_checked
  · exact seedRow272_checked
  · exact seedRow273_checked
  · exact seedRow274_checked
  · exact seedRow275_checked
  · exact seedRow276_checked
  · exact seedRow277_checked
  · exact seedRow278_checked
  · exact seedRow279_checked
  · exact seedRow280_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
