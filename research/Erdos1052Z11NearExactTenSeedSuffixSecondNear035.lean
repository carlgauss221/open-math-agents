import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow234 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨234, by decide +kernel⟩

private theorem seedRow234_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow234).drop 0).take 5).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow234) = true := by
  decide +kernel

private theorem seedRow234_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow234).drop 5).take 4).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow234) = true := by
  decide +kernel

private theorem seedRow234_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow234).drop 9).take 7).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow234) = true := by
  decide +kernel

private theorem seedRow234_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow234 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow234).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow234) = true
  refine all_of_verified_fourth_slice seedRow234_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow234).drop 5).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow234) = true
  refine all_of_verified_fourth_slice seedRow234_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow234).drop 9).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow234) = true
  refine all_of_verified_fourth_slice seedRow234_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow234).drop 16).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow234) = true
  decide +kernel

private def seedRow235 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨235, by decide +kernel⟩

private theorem seedRow235_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow235).drop 0).take 5).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow235) = true := by
  decide +kernel

private theorem seedRow235_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow235).drop 5).take 3).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow235) = true := by
  decide +kernel

private theorem seedRow235_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow235).drop 8).take 11).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow235) = true := by
  decide +kernel

private theorem seedRow235_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow235 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow235).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow235) = true
  refine all_of_verified_fourth_slice seedRow235_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow235).drop 5).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow235) = true
  refine all_of_verified_fourth_slice seedRow235_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow235).drop 8).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow235) = true
  refine all_of_verified_fourth_slice seedRow235_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow235).drop 19).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow235) = true
  decide +kernel

private def seedRow236 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨236, by decide +kernel⟩

private theorem seedRow236_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow236).drop 0).take 5).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow236) = true := by
  decide +kernel

private theorem seedRow236_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow236).drop 5).take 7).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow236) = true := by
  decide +kernel

private theorem seedRow236_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow236).drop 12).take 4).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow236) = true := by
  decide +kernel

private theorem seedRow236_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow236 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow236).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow236) = true
  refine all_of_verified_fourth_slice seedRow236_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow236).drop 5).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow236) = true
  refine all_of_verified_fourth_slice seedRow236_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow236).drop 12).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow236) = true
  refine all_of_verified_fourth_slice seedRow236_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow236).drop 16).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow236) = true
  decide +kernel

theorem secondNear_suffix_slice_035 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 234).take 3).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow234_checked
  · exact seedRow235_checked
  · exact seedRow236_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
