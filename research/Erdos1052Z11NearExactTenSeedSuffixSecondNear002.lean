import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow11 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨11, by decide +kernel⟩

private theorem seedRow11_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow11 = true := by
  decide +kernel

private def seedRow12 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨12, by decide +kernel⟩

private theorem seedRow12_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow12).drop 0).take 2).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow12) = true := by
  decide +kernel

private theorem seedRow12_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow12).drop 2).take 4).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow12) = true := by
  decide +kernel

private theorem seedRow12_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow12).drop 6).take 7).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow12) = true := by
  decide +kernel

private theorem seedRow12_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow12 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow12).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow12) = true
  refine all_of_verified_fourth_slice seedRow12_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow12).drop 2).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow12) = true
  refine all_of_verified_fourth_slice seedRow12_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow12).drop 6).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow12) = true
  refine all_of_verified_fourth_slice seedRow12_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow12).drop 13).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow12) = true
  decide +kernel

private def seedRow13 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨13, by decide +kernel⟩

private theorem seedRow13_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow13 = true := by
  decide +kernel

private def seedRow14 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨14, by decide +kernel⟩

private theorem seedRow14_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow14 = true := by
  decide +kernel

private def seedRow15 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨15, by decide +kernel⟩

private theorem seedRow15_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow15 = true := by
  decide +kernel

theorem secondNear_suffix_slice_002 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 11).take 5).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow11_checked
  · exact seedRow12_checked
  · exact seedRow13_checked
  · exact seedRow14_checked
  · exact seedRow15_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
