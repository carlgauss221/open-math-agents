import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow220 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨220, by decide +kernel⟩

private theorem seedRow220_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow220 = true := by
  decide +kernel

private def seedRow221 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨221, by decide +kernel⟩

private theorem seedRow221_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow221 = true := by
  decide +kernel

private def seedRow222 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨222, by decide +kernel⟩

private theorem seedRow222_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow222 = true := by
  decide +kernel

private def seedRow223 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨223, by decide +kernel⟩

private theorem seedRow223_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow223 = true := by
  decide +kernel

private def seedRow224 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨224, by decide +kernel⟩

private theorem seedRow224_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow224 = true := by
  decide +kernel

private def seedRow225 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨225, by decide +kernel⟩

private theorem seedRow225_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow225).drop 0).take 5).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow225) = true := by
  decide +kernel

private theorem seedRow225_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow225).drop 5).take 6).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow225) = true := by
  decide +kernel

private theorem seedRow225_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow225).drop 11).take 8).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow225) = true := by
  decide +kernel

private theorem seedRow225_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow225 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow225).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow225) = true
  refine all_of_verified_fourth_slice seedRow225_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow225).drop 5).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow225) = true
  refine all_of_verified_fourth_slice seedRow225_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow225).drop 11).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow225) = true
  refine all_of_verified_fourth_slice seedRow225_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow225).drop 19).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow225) = true
  decide +kernel

theorem firstFarther_suffix_slice_047 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 220).take 6).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow220_checked
  · exact seedRow221_checked
  · exact seedRow222_checked
  · exact seedRow223_checked
  · exact seedRow224_checked
  · exact seedRow225_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
