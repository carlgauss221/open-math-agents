import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow68 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨68, by decide +kernel⟩

private theorem seedRow68_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow68 = true := by
  decide +kernel

private def seedRow69 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨69, by decide +kernel⟩

private theorem seedRow69_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow69 = true := by
  decide +kernel

private def seedRow70 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨70, by decide +kernel⟩

private theorem seedRow70_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow70 = true := by
  decide +kernel

private def seedRow71 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨71, by decide +kernel⟩

private theorem seedRow71_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow71 = true := by
  decide +kernel

private def seedRow72 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨72, by decide +kernel⟩

private theorem seedRow72_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow72 = true := by
  decide +kernel

private def seedRow73 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨73, by decide +kernel⟩

private theorem seedRow73_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow73).drop 0).take 2).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow73) = true := by
  decide +kernel

private theorem seedRow73_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow73).drop 2).take 2).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow73) = true := by
  decide +kernel

private theorem seedRow73_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow73).drop 4).take 3).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow73) = true := by
  decide +kernel

private theorem seedRow73_part3 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow73).drop 7).take 8).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow73) = true := by
  decide +kernel

private theorem seedRow73_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow73 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow73).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow73) = true
  refine all_of_verified_fourth_slice seedRow73_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow73).drop 2).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow73) = true
  refine all_of_verified_fourth_slice seedRow73_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow73).drop 4).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow73) = true
  refine all_of_verified_fourth_slice seedRow73_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow73).drop 7).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow73) = true
  refine all_of_verified_fourth_slice seedRow73_part3 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow73).drop 15).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow73) = true
  decide +kernel

private def seedRow74 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨74, by decide +kernel⟩

private theorem seedRow74_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow74).drop 0).take 3).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow74) = true := by
  decide +kernel

private theorem seedRow74_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow74).drop 3).take 7).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow74) = true := by
  decide +kernel

private theorem seedRow74_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow74).drop 10).take 4).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow74) = true := by
  decide +kernel

private theorem seedRow74_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow74 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow74).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow74) = true
  refine all_of_verified_fourth_slice seedRow74_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow74).drop 3).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow74) = true
  refine all_of_verified_fourth_slice seedRow74_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow74).drop 10).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow74) = true
  refine all_of_verified_fourth_slice seedRow74_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow74).drop 14).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow74) = true
  decide +kernel

theorem secondNear_suffix_slice_011 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 68).take 7).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow68_checked
  · exact seedRow69_checked
  · exact seedRow70_checked
  · exact seedRow71_checked
  · exact seedRow72_checked
  · exact seedRow73_checked
  · exact seedRow74_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
