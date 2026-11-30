import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow93 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨93, by decide +kernel⟩

private theorem seedRow93_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow93).drop 0).take 2).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow93) = true := by
  decide +kernel

private theorem seedRow93_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow93).drop 2).take 1).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow93) = true := by
  decide +kernel

private theorem seedRow93_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow93).drop 3).take 4).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow93) = true := by
  decide +kernel

private theorem seedRow93_part3 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow93).drop 7).take 8).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow93) = true := by
  decide +kernel

private theorem seedRow93_part4 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow93).drop 15).take 1).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow93) = true := by
  decide +kernel

private theorem seedRow93_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow93 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow93).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow93) = true
  refine all_of_verified_fourth_slice seedRow93_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow93).drop 2).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow93) = true
  refine all_of_verified_fourth_slice seedRow93_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow93).drop 3).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow93) = true
  refine all_of_verified_fourth_slice seedRow93_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow93).drop 7).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow93) = true
  refine all_of_verified_fourth_slice seedRow93_part3 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow93).drop 15).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow93) = true
  refine all_of_verified_fourth_slice seedRow93_part4 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow93).drop 16).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow93) = true
  decide +kernel

private def seedRow94 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨94, by decide +kernel⟩

private theorem seedRow94_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow94).drop 0).take 4).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow94) = true := by
  decide +kernel

private theorem seedRow94_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow94).drop 4).take 6).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow94) = true := by
  decide +kernel

private theorem seedRow94_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow94).drop 10).take 6).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow94) = true := by
  decide +kernel

private theorem seedRow94_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow94 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow94).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow94) = true
  refine all_of_verified_fourth_slice seedRow94_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow94).drop 4).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow94) = true
  refine all_of_verified_fourth_slice seedRow94_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow94).drop 10).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow94) = true
  refine all_of_verified_fourth_slice seedRow94_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow94).drop 16).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow94) = true
  decide +kernel

theorem secondNear_suffix_slice_016 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 93).take 2).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow93_checked
  · exact seedRow94_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
