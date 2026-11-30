import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow329 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨329, by decide +kernel⟩

private theorem seedRow329_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow329).drop 0).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow329) = true := by
  decide +kernel

private theorem seedRow329_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow329).drop 4).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow329) = true := by
  decide +kernel

private theorem seedRow329_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow329).drop 8).take 11).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow329) = true := by
  decide +kernel

private theorem seedRow329_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow329 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow329).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow329) = true
  refine all_of_verified_fourth_slice seedRow329_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow329).drop 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow329) = true
  refine all_of_verified_fourth_slice seedRow329_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow329).drop 8).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow329) = true
  refine all_of_verified_fourth_slice seedRow329_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow329).drop 19).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow329) = true
  decide +kernel

private def seedRow330 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨330, by decide +kernel⟩

private theorem seedRow330_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow330).drop 0).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow330) = true := by
  decide +kernel

private theorem seedRow330_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow330).drop 6).take 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow330) = true := by
  decide +kernel

private theorem seedRow330_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow330).drop 13).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow330) = true := by
  decide +kernel

private theorem seedRow330_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow330 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow330).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow330) = true
  refine all_of_verified_fourth_slice seedRow330_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow330).drop 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow330) = true
  refine all_of_verified_fourth_slice seedRow330_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow330).drop 13).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow330) = true
  refine all_of_verified_fourth_slice seedRow330_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow330).drop 19).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow330) = true
  decide +kernel

private def seedRow331 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨331, by decide +kernel⟩

private theorem seedRow331_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow331).drop 0).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow331) = true := by
  decide +kernel

private theorem seedRow331_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow331).drop 5).take 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow331) = true := by
  decide +kernel

private theorem seedRow331_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow331).drop 12).take 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow331) = true := by
  decide +kernel

private theorem seedRow331_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow331 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow331).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow331) = true
  refine all_of_verified_fourth_slice seedRow331_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow331).drop 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow331) = true
  refine all_of_verified_fourth_slice seedRow331_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow331).drop 12).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow331) = true
  refine all_of_verified_fourth_slice seedRow331_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow331).drop 21).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow331) = true
  decide +kernel

theorem firstNear_suffix_slice_068 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 329).take 3).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow329_checked
  · exact seedRow330_checked
  · exact seedRow331_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
