import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow259 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨259, by decide +kernel⟩

private theorem seedRow259_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow259 = true := by
  decide +kernel

private def seedRow260 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨260, by decide +kernel⟩

private theorem seedRow260_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow260 = true := by
  decide +kernel

private def seedRow261 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨261, by decide +kernel⟩

private theorem seedRow261_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow261 = true := by
  decide +kernel

private def seedRow262 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨262, by decide +kernel⟩

private theorem seedRow262_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow262 = true := by
  decide +kernel

private def seedRow263 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨263, by decide +kernel⟩

private theorem seedRow263_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow263 = true := by
  decide +kernel

private def seedRow264 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨264, by decide +kernel⟩

private theorem seedRow264_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow264).drop 0).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow264) = true := by
  decide +kernel

private theorem seedRow264_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow264).drop 3).take 5).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow264) = true := by
  decide +kernel

private theorem seedRow264_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow264).drop 8).take 7).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow264) = true := by
  decide +kernel

private theorem seedRow264_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow264 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow264).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow264) = true
  refine all_of_verified_fourth_slice seedRow264_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow264).drop 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow264) = true
  refine all_of_verified_fourth_slice seedRow264_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow264).drop 8).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow264) = true
  refine all_of_verified_fourth_slice seedRow264_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow264).drop 15).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow264) = true
  decide +kernel

theorem firstFarther_suffix_slice_054 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 259).take 6).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow259_checked
  · exact seedRow260_checked
  · exact seedRow261_checked
  · exact seedRow262_checked
  · exact seedRow263_checked
  · exact seedRow264_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
