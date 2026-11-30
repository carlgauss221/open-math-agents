import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow286 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨286, by decide +kernel⟩

private theorem seedRow286_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow286).drop 0).take 2).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow286) = true := by
  decide +kernel

private theorem seedRow286_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow286).drop 2).take 9).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow286) = true := by
  decide +kernel

private theorem seedRow286_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow286 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow286).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow286) = true
  refine all_of_verified_fourth_slice seedRow286_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow286).drop 2).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow286) = true
  refine all_of_verified_fourth_slice seedRow286_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow286).drop 11).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow286) = true
  decide +kernel

private def seedRow287 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨287, by decide +kernel⟩

private theorem seedRow287_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow287 = true := by
  decide +kernel

private def seedRow288 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨288, by decide +kernel⟩

private theorem seedRow288_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow288 = true := by
  decide +kernel

private def seedRow289 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨289, by decide +kernel⟩

private theorem seedRow289_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow289 = true := by
  decide +kernel

private def seedRow290 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨290, by decide +kernel⟩

private theorem seedRow290_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow290 = true := by
  decide +kernel

private def seedRow291 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨291, by decide +kernel⟩

private theorem seedRow291_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow291 = true := by
  decide +kernel

private def seedRow292 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨292, by decide +kernel⟩

private theorem seedRow292_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow292 = true := by
  decide +kernel

private def seedRow293 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨293, by decide +kernel⟩

private theorem seedRow293_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow293 = true := by
  decide +kernel

private def seedRow294 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨294, by decide +kernel⟩

private theorem seedRow294_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow294 = true := by
  decide +kernel

private def seedRow295 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨295, by decide +kernel⟩

private theorem seedRow295_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow295 = true := by
  decide +kernel

private def seedRow296 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨296, by decide +kernel⟩

private theorem seedRow296_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow296 = true := by
  decide +kernel

private def seedRow297 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨297, by decide +kernel⟩

private theorem seedRow297_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow297 = true := by
  decide +kernel

private def seedRow298 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨298, by decide +kernel⟩

private theorem seedRow298_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow298 = true := by
  decide +kernel

private def seedRow299 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨299, by decide +kernel⟩

private theorem seedRow299_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow299 = true := by
  decide +kernel

theorem firstFarther_suffix_slice_058 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 286).take 14).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow286_checked
  · exact seedRow287_checked
  · exact seedRow288_checked
  · exact seedRow289_checked
  · exact seedRow290_checked
  · exact seedRow291_checked
  · exact seedRow292_checked
  · exact seedRow293_checked
  · exact seedRow294_checked
  · exact seedRow295_checked
  · exact seedRow296_checked
  · exact seedRow297_checked
  · exact seedRow298_checked
  · exact seedRow299_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
