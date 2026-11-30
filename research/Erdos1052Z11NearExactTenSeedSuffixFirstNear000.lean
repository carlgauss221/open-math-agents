import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow0 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨0, by decide +kernel⟩

private theorem seedRow0_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow0).drop 0).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow0) = true := by
  decide +kernel

private theorem seedRow0_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow0).drop 3).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow0) = true := by
  decide +kernel

private theorem seedRow0_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow0).drop 7).take 8).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow0) = true := by
  decide +kernel

private theorem seedRow0_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow0 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow0).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow0) = true
  refine all_of_verified_fourth_slice seedRow0_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow0).drop 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow0) = true
  refine all_of_verified_fourth_slice seedRow0_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow0).drop 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow0) = true
  refine all_of_verified_fourth_slice seedRow0_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow0).drop 15).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow0) = true
  decide +kernel

private def seedRow1 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨1, by decide +kernel⟩

private theorem seedRow1_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow1).drop 0).take 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow1) = true := by
  decide +kernel

private theorem seedRow1_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow1).drop 2).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow1) = true := by
  decide +kernel

private theorem seedRow1_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow1).drop 5).take 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow1) = true := by
  decide +kernel

private theorem seedRow1_part3 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow1).drop 14).take 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow1) = true := by
  decide +kernel

private theorem seedRow1_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow1 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow1).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow1) = true
  refine all_of_verified_fourth_slice seedRow1_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow1).drop 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow1) = true
  refine all_of_verified_fourth_slice seedRow1_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow1).drop 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow1) = true
  refine all_of_verified_fourth_slice seedRow1_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow1).drop 14).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow1) = true
  refine all_of_verified_fourth_slice seedRow1_part3 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow1).drop 16).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow1) = true
  decide +kernel

theorem firstNear_suffix_slice_000 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 0).take 2).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow0_checked
  · exact seedRow1_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
