import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow194 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨194, by decide +kernel⟩

private theorem seedRow194_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow194).drop 0).take 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow194) = true := by
  decide +kernel

private theorem seedRow194_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow194).drop 4).take 10).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow194) = true := by
  decide +kernel

private theorem seedRow194_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow194 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow194).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow194) = true
  refine all_of_verified_fourth_slice seedRow194_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow194).drop 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow194) = true
  refine all_of_verified_fourth_slice seedRow194_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow194).drop 14).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow194) = true
  decide +kernel

private def seedRow195 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨195, by decide +kernel⟩

private theorem seedRow195_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow195 = true := by
  decide +kernel

private def seedRow196 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨196, by decide +kernel⟩

private theorem seedRow196_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow196 = true := by
  decide +kernel

private def seedRow197 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨197, by decide +kernel⟩

private theorem seedRow197_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow197 = true := by
  decide +kernel

private def seedRow198 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨198, by decide +kernel⟩

private theorem seedRow198_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow198 = true := by
  decide +kernel

private def seedRow199 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨199, by decide +kernel⟩

private theorem seedRow199_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow199 = true := by
  decide +kernel

private def seedRow200 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨200, by decide +kernel⟩

private theorem seedRow200_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow200 = true := by
  decide +kernel

private def seedRow201 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨201, by decide +kernel⟩

private theorem seedRow201_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow201 = true := by
  decide +kernel

theorem firstFarther_suffix_slice_043 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 194).take 8).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow194_checked
  · exact seedRow195_checked
  · exact seedRow196_checked
  · exact seedRow197_checked
  · exact seedRow198_checked
  · exact seedRow199_checked
  · exact seedRow200_checked
  · exact seedRow201_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
