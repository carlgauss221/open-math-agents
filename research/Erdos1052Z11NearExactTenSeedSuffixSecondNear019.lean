import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow106 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨106, by decide +kernel⟩

private theorem seedRow106_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow106 = true := by
  decide +kernel

private def seedRow107 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨107, by decide +kernel⟩

private theorem seedRow107_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow107 = true := by
  decide +kernel

private def seedRow108 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨108, by decide +kernel⟩

private theorem seedRow108_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow108 = true := by
  decide +kernel

private def seedRow109 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨109, by decide +kernel⟩

private theorem seedRow109_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow109).drop 0).take 3).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow109) = true := by
  decide +kernel

private theorem seedRow109_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow109).drop 3).take 8).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow109) = true := by
  decide +kernel

private theorem seedRow109_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow109).drop 11).take 4).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow109) = true := by
  decide +kernel

private theorem seedRow109_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow109 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow109).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow109) = true
  refine all_of_verified_fourth_slice seedRow109_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow109).drop 3).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow109) = true
  refine all_of_verified_fourth_slice seedRow109_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow109).drop 11).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow109) = true
  refine all_of_verified_fourth_slice seedRow109_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow109).drop 15).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow109) = true
  decide +kernel

theorem secondNear_suffix_slice_019 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 106).take 4).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow106_checked
  · exact seedRow107_checked
  · exact seedRow108_checked
  · exact seedRow109_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
