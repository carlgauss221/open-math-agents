import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow271 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨271, by decide +kernel⟩

private theorem seedRow271_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow271).drop 0).take 7).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow271) = true := by
  decide +kernel

private theorem seedRow271_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow271).drop 7).take 6).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow271) = true := by
  decide +kernel

private theorem seedRow271_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow271).drop 13).take 6).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow271) = true := by
  decide +kernel

private theorem seedRow271_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow271 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow271).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow271) = true
  refine all_of_verified_fourth_slice seedRow271_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow271).drop 7).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow271) = true
  refine all_of_verified_fourth_slice seedRow271_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow271).drop 13).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow271) = true
  refine all_of_verified_fourth_slice seedRow271_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow271).drop 19).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow271) = true
  decide +kernel

private def seedRow272 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨272, by decide +kernel⟩

private theorem seedRow272_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow272 = true := by
  decide +kernel

private def seedRow273 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨273, by decide +kernel⟩

private theorem seedRow273_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow273 = true := by
  decide +kernel

private def seedRow274 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨274, by decide +kernel⟩

private theorem seedRow274_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow274 = true := by
  decide +kernel

private def seedRow275 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨275, by decide +kernel⟩

private theorem seedRow275_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow275 = true := by
  decide +kernel

theorem secondNear_suffix_slice_041 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 271).take 5).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow271_checked
  · exact seedRow272_checked
  · exact seedRow273_checked
  · exact seedRow274_checked
  · exact seedRow275_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
