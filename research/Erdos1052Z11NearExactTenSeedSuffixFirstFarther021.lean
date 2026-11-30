import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow92 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨92, by decide +kernel⟩

private theorem seedRow92_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow92 = true := by
  decide +kernel

private def seedRow93 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨93, by decide +kernel⟩

private theorem seedRow93_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow93 = true := by
  decide +kernel

private def seedRow94 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨94, by decide +kernel⟩

private theorem seedRow94_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow94 = true := by
  decide +kernel

private def seedRow95 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨95, by decide +kernel⟩

private theorem seedRow95_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow95 = true := by
  decide +kernel

private def seedRow96 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨96, by decide +kernel⟩

private theorem seedRow96_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow96 = true := by
  decide +kernel

private def seedRow97 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨97, by decide +kernel⟩

private theorem seedRow97_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow97).drop 0).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow97) = true := by
  decide +kernel

private theorem seedRow97_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow97).drop 3).take 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow97) = true := by
  decide +kernel

private theorem seedRow97_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow97).drop 7).take 10).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow97) = true := by
  decide +kernel

private theorem seedRow97_part3 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow97).drop 17).take 2).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow97) = true := by
  decide +kernel

private theorem seedRow97_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow97 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow97).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow97) = true
  refine all_of_verified_fourth_slice seedRow97_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow97).drop 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow97) = true
  refine all_of_verified_fourth_slice seedRow97_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow97).drop 7).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow97) = true
  refine all_of_verified_fourth_slice seedRow97_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow97).drop 17).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow97) = true
  refine all_of_verified_fourth_slice seedRow97_part3 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow97).drop 19).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow97) = true
  decide +kernel

theorem firstFarther_suffix_slice_021 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 92).take 6).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow92_checked
  · exact seedRow93_checked
  · exact seedRow94_checked
  · exact seedRow95_checked
  · exact seedRow96_checked
  · exact seedRow97_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
