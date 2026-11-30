import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow62 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨62, by decide +kernel⟩

private theorem seedRow62_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow62).drop 0).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow62) = true := by
  decide +kernel

private theorem seedRow62_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow62).drop 5).take 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow62) = true := by
  decide +kernel

private theorem seedRow62_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow62).drop 12).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow62) = true := by
  decide +kernel

private theorem seedRow62_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow62 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow62).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow62) = true
  refine all_of_verified_fourth_slice seedRow62_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow62).drop 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow62) = true
  refine all_of_verified_fourth_slice seedRow62_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow62).drop 12).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow62) = true
  refine all_of_verified_fourth_slice seedRow62_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow62).drop 15).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow62) = true
  decide +kernel

private def seedRow63 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨63, by decide +kernel⟩

private theorem seedRow63_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow63 = true := by
  decide +kernel

private def seedRow64 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨64, by decide +kernel⟩

private theorem seedRow64_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow64 = true := by
  decide +kernel

private def seedRow65 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨65, by decide +kernel⟩

private theorem seedRow65_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow65 = true := by
  decide +kernel

private def seedRow66 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨66, by decide +kernel⟩

private theorem seedRow66_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow66 = true := by
  decide +kernel

private def seedRow67 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨67, by decide +kernel⟩

private theorem seedRow67_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow67 = true := by
  decide +kernel

private def seedRow68 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨68, by decide +kernel⟩

private theorem seedRow68_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow68 = true := by
  decide +kernel

theorem firstNear_suffix_slice_013 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 62).take 7).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow62_checked
  · exact seedRow63_checked
  · exact seedRow64_checked
  · exact seedRow65_checked
  · exact seedRow66_checked
  · exact seedRow67_checked
  · exact seedRow68_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
