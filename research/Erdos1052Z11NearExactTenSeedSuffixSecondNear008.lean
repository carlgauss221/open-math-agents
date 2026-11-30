import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow44 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨44, by decide +kernel⟩

private theorem seedRow44_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow44).drop 0).take 4).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow44) = true := by
  decide +kernel

private theorem seedRow44_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow44).drop 4).take 8).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow44) = true := by
  decide +kernel

private theorem seedRow44_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow44).drop 12).take 1).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow44) = true := by
  decide +kernel

private theorem seedRow44_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow44 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow44).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow44) = true
  refine all_of_verified_fourth_slice seedRow44_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow44).drop 4).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow44) = true
  refine all_of_verified_fourth_slice seedRow44_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow44).drop 12).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow44) = true
  refine all_of_verified_fourth_slice seedRow44_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow44).drop 13).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow44) = true
  decide +kernel

private def seedRow45 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨45, by decide +kernel⟩

private theorem seedRow45_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow45 = true := by
  decide +kernel

private def seedRow46 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨46, by decide +kernel⟩

private theorem seedRow46_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow46 = true := by
  decide +kernel

private def seedRow47 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨47, by decide +kernel⟩

private theorem seedRow47_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow47 = true := by
  decide +kernel

private def seedRow48 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨48, by decide +kernel⟩

private theorem seedRow48_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow48 = true := by
  decide +kernel

private def seedRow49 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨49, by decide +kernel⟩

private theorem seedRow49_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow49 = true := by
  decide +kernel

private def seedRow50 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨50, by decide +kernel⟩

private theorem seedRow50_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow50 = true := by
  decide +kernel

private def seedRow51 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨51, by decide +kernel⟩

private theorem seedRow51_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow51 = true := by
  decide +kernel

theorem secondNear_suffix_slice_008 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 44).take 8).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow44_checked
  · exact seedRow45_checked
  · exact seedRow46_checked
  · exact seedRow47_checked
  · exact seedRow48_checked
  · exact seedRow49_checked
  · exact seedRow50_checked
  · exact seedRow51_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
