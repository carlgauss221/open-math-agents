import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow114 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨114, by decide +kernel⟩

private theorem seedRow114_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow114 = true := by
  decide +kernel

private def seedRow115 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨115, by decide +kernel⟩

private theorem seedRow115_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow115 = true := by
  decide +kernel

private def seedRow116 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨116, by decide +kernel⟩

private theorem seedRow116_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow116 = true := by
  decide +kernel

private def seedRow117 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨117, by decide +kernel⟩

private theorem seedRow117_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow117 = true := by
  decide +kernel

private def seedRow118 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨118, by decide +kernel⟩

private theorem seedRow118_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow118 = true := by
  decide +kernel

private def seedRow119 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨119, by decide +kernel⟩

private theorem seedRow119_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow119).drop 0).take 5).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow119) = true := by
  decide +kernel

private theorem seedRow119_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow119).drop 5).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow119) = true := by
  decide +kernel

private theorem seedRow119_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow119).drop 8).take 9).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow119) = true := by
  decide +kernel

private theorem seedRow119_part3 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow119).drop 17).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow119) = true := by
  decide +kernel

private theorem seedRow119_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow119 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow119).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow119) = true
  refine all_of_verified_fourth_slice seedRow119_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow119).drop 5).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow119) = true
  refine all_of_verified_fourth_slice seedRow119_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow119).drop 8).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow119) = true
  refine all_of_verified_fourth_slice seedRow119_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow119).drop 17).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow119) = true
  refine all_of_verified_fourth_slice seedRow119_part3 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow119).drop 20).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow119) = true
  decide +kernel

theorem firstFarther_suffix_slice_026 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 114).take 6).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow114_checked
  · exact seedRow115_checked
  · exact seedRow116_checked
  · exact seedRow117_checked
  · exact seedRow118_checked
  · exact seedRow119_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
