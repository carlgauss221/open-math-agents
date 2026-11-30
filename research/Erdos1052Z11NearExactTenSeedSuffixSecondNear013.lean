import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow81 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨81, by decide +kernel⟩

private theorem seedRow81_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow81).drop 0).take 5).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow81) = true := by
  decide +kernel

private theorem seedRow81_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow81).drop 5).take 4).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow81) = true := by
  decide +kernel

private theorem seedRow81_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow81).drop 9).take 6).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow81) = true := by
  decide +kernel

private theorem seedRow81_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow81 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow81).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow81) = true
  refine all_of_verified_fourth_slice seedRow81_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow81).drop 5).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow81) = true
  refine all_of_verified_fourth_slice seedRow81_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow81).drop 9).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow81) = true
  refine all_of_verified_fourth_slice seedRow81_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow81).drop 15).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow81) = true
  decide +kernel

private def seedRow82 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨82, by decide +kernel⟩

private theorem seedRow82_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow82).drop 0).take 1).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow82) = true := by
  decide +kernel

private theorem seedRow82_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow82).drop 1).take 3).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow82) = true := by
  decide +kernel

private theorem seedRow82_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow82).drop 4).take 11).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow82) = true := by
  decide +kernel

private theorem seedRow82_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow82 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow82).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow82) = true
  refine all_of_verified_fourth_slice seedRow82_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow82).drop 1).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow82) = true
  refine all_of_verified_fourth_slice seedRow82_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow82).drop 4).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow82) = true
  refine all_of_verified_fourth_slice seedRow82_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow82).drop 15).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow82) = true
  decide +kernel

theorem secondNear_suffix_slice_013 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 81).take 2).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow81_checked
  · exact seedRow82_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
