import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow192 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨192, by decide +kernel⟩

private theorem seedRow192_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow192).drop 0).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow192) = true := by
  decide +kernel

private theorem seedRow192_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow192).drop 4).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow192) = true := by
  decide +kernel

private theorem seedRow192_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow192).drop 7).take 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow192) = true := by
  decide +kernel

private theorem seedRow192_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow192 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow192).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow192) = true
  refine all_of_verified_fourth_slice seedRow192_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow192).drop 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow192) = true
  refine all_of_verified_fourth_slice seedRow192_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow192).drop 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow192) = true
  refine all_of_verified_fourth_slice seedRow192_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow192).drop 16).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow192) = true
  decide +kernel

private def seedRow193 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨193, by decide +kernel⟩

private theorem seedRow193_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow193).drop 0).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow193) = true := by
  decide +kernel

private theorem seedRow193_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow193).drop 4).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow193) = true := by
  decide +kernel

private theorem seedRow193_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow193).drop 10).take 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow193) = true := by
  decide +kernel

private theorem seedRow193_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow193 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow193).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow193) = true
  refine all_of_verified_fourth_slice seedRow193_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow193).drop 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow193) = true
  refine all_of_verified_fourth_slice seedRow193_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow193).drop 10).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow193) = true
  refine all_of_verified_fourth_slice seedRow193_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow193).drop 17).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow193) = true
  decide +kernel

theorem firstNear_suffix_slice_042 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 192).take 2).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow192_checked
  · exact seedRow193_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
