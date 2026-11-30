import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow364 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨364, by decide +kernel⟩

private theorem seedRow364_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow364).drop 0).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow364) = true := by
  decide +kernel

private theorem seedRow364_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow364).drop 4).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow364) = true := by
  decide +kernel

private theorem seedRow364_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow364).drop 9).take 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow364) = true := by
  decide +kernel

private theorem seedRow364_part3 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow364).drop 18).take 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow364) = true := by
  decide +kernel

private theorem seedRow364_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow364 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow364).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow364) = true
  refine all_of_verified_fourth_slice seedRow364_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow364).drop 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow364) = true
  refine all_of_verified_fourth_slice seedRow364_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow364).drop 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow364) = true
  refine all_of_verified_fourth_slice seedRow364_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow364).drop 18).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow364) = true
  refine all_of_verified_fourth_slice seedRow364_part3 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow364).drop 20).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow364) = true
  decide +kernel

private def seedRow365 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨365, by decide +kernel⟩

private theorem seedRow365_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow365).drop 0).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow365) = true := by
  decide +kernel

private theorem seedRow365_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow365).drop 5).take 8).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow365) = true := by
  decide +kernel

private theorem seedRow365_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow365).drop 13).take 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow365) = true := by
  decide +kernel

private theorem seedRow365_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow365 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow365).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow365) = true
  refine all_of_verified_fourth_slice seedRow365_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow365).drop 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow365) = true
  refine all_of_verified_fourth_slice seedRow365_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow365).drop 13).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow365) = true
  refine all_of_verified_fourth_slice seedRow365_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow365).drop 15).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow365) = true
  decide +kernel

private def seedRow366 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨366, by decide +kernel⟩

private theorem seedRow366_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow366 = true := by
  decide +kernel

theorem firstNear_suffix_slice_075 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 364).take 3).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow364_checked
  · exact seedRow365_checked
  · exact seedRow366_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
