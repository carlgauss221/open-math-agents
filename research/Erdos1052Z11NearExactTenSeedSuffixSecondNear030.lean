import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow204 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨204, by decide +kernel⟩

private theorem seedRow204_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow204).drop 0).take 4).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow204) = true := by
  decide +kernel

private theorem seedRow204_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow204).drop 4).take 5).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow204) = true := by
  decide +kernel

private theorem seedRow204_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow204).drop 9).take 4).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow204) = true := by
  decide +kernel

private theorem seedRow204_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow204 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow204).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow204) = true
  refine all_of_verified_fourth_slice seedRow204_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow204).drop 4).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow204) = true
  refine all_of_verified_fourth_slice seedRow204_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow204).drop 9).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow204) = true
  refine all_of_verified_fourth_slice seedRow204_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow204).drop 13).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow204) = true
  decide +kernel

private def seedRow205 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨205, by decide +kernel⟩

private theorem seedRow205_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow205).drop 0).take 1).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow205) = true := by
  decide +kernel

private theorem seedRow205_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow205).drop 1).take 5).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow205) = true := by
  decide +kernel

private theorem seedRow205_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow205).drop 6).take 8).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow205) = true := by
  decide +kernel

private theorem seedRow205_part3 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow205).drop 14).take 3).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow205) = true := by
  decide +kernel

private theorem seedRow205_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow205 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow205).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow205) = true
  refine all_of_verified_fourth_slice seedRow205_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow205).drop 1).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow205) = true
  refine all_of_verified_fourth_slice seedRow205_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow205).drop 6).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow205) = true
  refine all_of_verified_fourth_slice seedRow205_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow205).drop 14).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow205) = true
  refine all_of_verified_fourth_slice seedRow205_part3 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow205).drop 17).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow205) = true
  decide +kernel

theorem secondNear_suffix_slice_030 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 204).take 2).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow204_checked
  · exact seedRow205_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
