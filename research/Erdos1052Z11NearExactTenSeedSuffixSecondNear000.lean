import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow0 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨0, by decide +kernel⟩

private theorem seedRow0_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow0).drop 0).take 1).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow0) = true := by
  decide +kernel

private theorem seedRow0_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow0).drop 1).take 2).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow0) = true := by
  decide +kernel

private theorem seedRow0_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow0).drop 3).take 8).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow0) = true := by
  decide +kernel

private theorem seedRow0_part3 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow0).drop 11).take 5).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow0) = true := by
  decide +kernel

private theorem seedRow0_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow0 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow0).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow0) = true
  refine all_of_verified_fourth_slice seedRow0_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow0).drop 1).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow0) = true
  refine all_of_verified_fourth_slice seedRow0_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow0).drop 3).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow0) = true
  refine all_of_verified_fourth_slice seedRow0_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow0).drop 11).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow0) = true
  refine all_of_verified_fourth_slice seedRow0_part3 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow0).drop 16).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow0) = true
  decide +kernel

private def seedRow1 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨1, by decide +kernel⟩

private theorem seedRow1_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow1 = true := by
  decide +kernel

private def seedRow2 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨2, by decide +kernel⟩

private theorem seedRow2_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow2 = true := by
  decide +kernel

theorem secondNear_suffix_slice_000 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 0).take 3).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow0_checked
  · exact seedRow1_checked
  · exact seedRow2_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
