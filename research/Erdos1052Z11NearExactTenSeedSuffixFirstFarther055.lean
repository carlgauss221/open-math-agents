import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow265 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨265, by decide +kernel⟩

private theorem seedRow265_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow265).drop 0).take 2).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow265) = true := by
  decide +kernel

private theorem seedRow265_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow265).drop 2).take 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow265) = true := by
  decide +kernel

private theorem seedRow265_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow265).drop 6).take 8).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow265) = true := by
  decide +kernel

private theorem seedRow265_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow265 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow265).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow265) = true
  refine all_of_verified_fourth_slice seedRow265_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow265).drop 2).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow265) = true
  refine all_of_verified_fourth_slice seedRow265_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow265).drop 6).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow265) = true
  refine all_of_verified_fourth_slice seedRow265_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow265).drop 14).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow265) = true
  decide +kernel

private def seedRow266 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨266, by decide +kernel⟩

private theorem seedRow266_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow266 = true := by
  decide +kernel

private def seedRow267 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨267, by decide +kernel⟩

private theorem seedRow267_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow267 = true := by
  decide +kernel

private def seedRow268 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨268, by decide +kernel⟩

private theorem seedRow268_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow268 = true := by
  decide +kernel

private def seedRow269 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨269, by decide +kernel⟩

private theorem seedRow269_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow269 = true := by
  decide +kernel

private def seedRow270 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨270, by decide +kernel⟩

private theorem seedRow270_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow270 = true := by
  decide +kernel

theorem firstFarther_suffix_slice_055 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 265).take 6).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow265_checked
  · exact seedRow266_checked
  · exact seedRow267_checked
  · exact seedRow268_checked
  · exact seedRow269_checked
  · exact seedRow270_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
