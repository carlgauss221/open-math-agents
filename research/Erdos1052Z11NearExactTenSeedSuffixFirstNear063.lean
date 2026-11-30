import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow311 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨311, by decide +kernel⟩

private theorem seedRow311_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow311).drop 0).take 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow311) = true := by
  decide +kernel

private theorem seedRow311_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow311).drop 2).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow311) = true := by
  decide +kernel

private theorem seedRow311_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow311).drop 8).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow311) = true := by
  decide +kernel

private theorem seedRow311_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow311 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow311).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow311) = true
  refine all_of_verified_fourth_slice seedRow311_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow311).drop 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow311) = true
  refine all_of_verified_fourth_slice seedRow311_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow311).drop 8).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow311) = true
  refine all_of_verified_fourth_slice seedRow311_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow311).drop 14).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow311) = true
  decide +kernel

private def seedRow312 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨312, by decide +kernel⟩

private theorem seedRow312_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow312).drop 0).take 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow312) = true := by
  decide +kernel

private theorem seedRow312_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow312).drop 2).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow312) = true := by
  decide +kernel

private theorem seedRow312_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow312).drop 8).take 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow312) = true := by
  decide +kernel

private theorem seedRow312_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow312 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow312).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow312) = true
  refine all_of_verified_fourth_slice seedRow312_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow312).drop 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow312) = true
  refine all_of_verified_fourth_slice seedRow312_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow312).drop 8).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow312) = true
  refine all_of_verified_fourth_slice seedRow312_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow312).drop 15).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow312) = true
  decide +kernel

theorem firstNear_suffix_slice_063 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 311).take 2).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow311_checked
  · exact seedRow312_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
