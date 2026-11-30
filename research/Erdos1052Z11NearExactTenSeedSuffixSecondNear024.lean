import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow135 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨135, by decide +kernel⟩

private theorem seedRow135_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow135 = true := by
  decide +kernel

private def seedRow136 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨136, by decide +kernel⟩

private theorem seedRow136_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow136).drop 0).take 5).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow136) = true := by
  decide +kernel

private theorem seedRow136_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow136).drop 5).take 6).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow136) = true := by
  decide +kernel

private theorem seedRow136_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow136).drop 11).take 7).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow136) = true := by
  decide +kernel

private theorem seedRow136_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow136 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow136).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow136) = true
  refine all_of_verified_fourth_slice seedRow136_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow136).drop 5).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow136) = true
  refine all_of_verified_fourth_slice seedRow136_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow136).drop 11).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow136) = true
  refine all_of_verified_fourth_slice seedRow136_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow136).drop 18).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow136) = true
  decide +kernel

private def seedRow137 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨137, by decide +kernel⟩

private theorem seedRow137_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow137).drop 0).take 6).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow137) = true := by
  decide +kernel

private theorem seedRow137_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow137).drop 6).take 9).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow137) = true := by
  decide +kernel

private theorem seedRow137_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow137).drop 15).take 2).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow137) = true := by
  decide +kernel

private theorem seedRow137_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow137 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow137).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow137) = true
  refine all_of_verified_fourth_slice seedRow137_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow137).drop 6).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow137) = true
  refine all_of_verified_fourth_slice seedRow137_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow137).drop 15).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow137) = true
  refine all_of_verified_fourth_slice seedRow137_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow137).drop 17).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow137) = true
  decide +kernel

private def seedRow138 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨138, by decide +kernel⟩

private theorem seedRow138_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow138 = true := by
  decide +kernel

private def seedRow139 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨139, by decide +kernel⟩

private theorem seedRow139_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow139 = true := by
  decide +kernel

private def seedRow140 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨140, by decide +kernel⟩

private theorem seedRow140_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow140 = true := by
  decide +kernel

theorem secondNear_suffix_slice_024 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 135).take 6).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow135_checked
  · exact seedRow136_checked
  · exact seedRow137_checked
  · exact seedRow138_checked
  · exact seedRow139_checked
  · exact seedRow140_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
