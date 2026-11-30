import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow226 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨226, by decide +kernel⟩

private theorem seedRow226_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow226).drop 0).take 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow226) = true := by
  decide +kernel

private theorem seedRow226_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow226).drop 4).take 5).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow226) = true := by
  decide +kernel

private theorem seedRow226_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow226).drop 9).take 7).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow226) = true := by
  decide +kernel

private theorem seedRow226_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow226 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow226).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow226) = true
  refine all_of_verified_fourth_slice seedRow226_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow226).drop 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow226) = true
  refine all_of_verified_fourth_slice seedRow226_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow226).drop 9).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow226) = true
  refine all_of_verified_fourth_slice seedRow226_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow226).drop 16).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow226) = true
  decide +kernel

private def seedRow227 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨227, by decide +kernel⟩

private theorem seedRow227_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow227 = true := by
  decide +kernel

private def seedRow228 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨228, by decide +kernel⟩

private theorem seedRow228_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow228 = true := by
  decide +kernel

private def seedRow229 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨229, by decide +kernel⟩

private theorem seedRow229_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow229 = true := by
  decide +kernel

theorem firstFarther_suffix_slice_048 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 226).take 4).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow226_checked
  · exact seedRow227_checked
  · exact seedRow228_checked
  · exact seedRow229_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
