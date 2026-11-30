import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow340 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨340, by decide +kernel⟩

private theorem seedRow340_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow340).drop 0).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow340) = true := by
  decide +kernel

private theorem seedRow340_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow340).drop 6).take 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow340) = true := by
  decide +kernel

private theorem seedRow340_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow340).drop 13).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow340) = true := by
  decide +kernel

private theorem seedRow340_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow340 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow340).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow340) = true
  refine all_of_verified_fourth_slice seedRow340_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow340).drop 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow340) = true
  refine all_of_verified_fourth_slice seedRow340_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow340).drop 13).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow340) = true
  refine all_of_verified_fourth_slice seedRow340_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow340).drop 18).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow340) = true
  decide +kernel

private def seedRow341 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨341, by decide +kernel⟩

private theorem seedRow341_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow341 = true := by
  decide +kernel

private def seedRow342 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨342, by decide +kernel⟩

private theorem seedRow342_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow342 = true := by
  decide +kernel

theorem firstNear_suffix_slice_070 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 340).take 3).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow340_checked
  · exact seedRow341_checked
  · exact seedRow342_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
