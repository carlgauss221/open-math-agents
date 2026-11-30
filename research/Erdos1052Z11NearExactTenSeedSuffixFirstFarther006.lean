import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow22 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨22, by decide +kernel⟩

private theorem seedRow22_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow22).drop 0).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow22) = true := by
  decide +kernel

private theorem seedRow22_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow22).drop 3).take 6).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow22) = true := by
  decide +kernel

private theorem seedRow22_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow22).drop 9).take 7).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow22) = true := by
  decide +kernel

private theorem seedRow22_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow22 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow22).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow22) = true
  refine all_of_verified_fourth_slice seedRow22_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow22).drop 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow22) = true
  refine all_of_verified_fourth_slice seedRow22_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow22).drop 9).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow22) = true
  refine all_of_verified_fourth_slice seedRow22_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow22).drop 16).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow22) = true
  decide +kernel

private def seedRow23 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨23, by decide +kernel⟩

private theorem seedRow23_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow23 = true := by
  decide +kernel

private def seedRow24 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨24, by decide +kernel⟩

private theorem seedRow24_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow24 = true := by
  decide +kernel

private def seedRow25 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨25, by decide +kernel⟩

private theorem seedRow25_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow25 = true := by
  decide +kernel

private def seedRow26 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨26, by decide +kernel⟩

private theorem seedRow26_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow26 = true := by
  decide +kernel

private def seedRow27 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨27, by decide +kernel⟩

private theorem seedRow27_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow27 = true := by
  decide +kernel

theorem firstFarther_suffix_slice_006 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 22).take 6).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow22_checked
  · exact seedRow23_checked
  · exact seedRow24_checked
  · exact seedRow25_checked
  · exact seedRow26_checked
  · exact seedRow27_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
