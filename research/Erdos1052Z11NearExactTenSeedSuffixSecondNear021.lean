import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow115 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨115, by decide +kernel⟩

private theorem seedRow115_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow115 = true := by
  decide +kernel

private def seedRow116 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨116, by decide +kernel⟩

private theorem seedRow116_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow116 = true := by
  decide +kernel

private def seedRow117 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨117, by decide +kernel⟩

private theorem seedRow117_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow117 = true := by
  decide +kernel

private def seedRow118 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨118, by decide +kernel⟩

private theorem seedRow118_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow118 = true := by
  decide +kernel

private def seedRow119 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨119, by decide +kernel⟩

private theorem seedRow119_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow119).drop 0).take 2).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow119) = true := by
  decide +kernel

private theorem seedRow119_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow119).drop 2).take 3).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow119) = true := by
  decide +kernel

private theorem seedRow119_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow119).drop 5).take 9).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow119) = true := by
  decide +kernel

private theorem seedRow119_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow119 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow119).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow119) = true
  refine all_of_verified_fourth_slice seedRow119_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow119).drop 2).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow119) = true
  refine all_of_verified_fourth_slice seedRow119_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow119).drop 5).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow119) = true
  refine all_of_verified_fourth_slice seedRow119_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow119).drop 14).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow119) = true
  decide +kernel

private def seedRow120 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨120, by decide +kernel⟩

private theorem seedRow120_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow120 = true := by
  decide +kernel

private def seedRow121 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨121, by decide +kernel⟩

private theorem seedRow121_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow121 = true := by
  decide +kernel

theorem secondNear_suffix_slice_021 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 115).take 7).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow115_checked
  · exact seedRow116_checked
  · exact seedRow117_checked
  · exact seedRow118_checked
  · exact seedRow119_checked
  · exact seedRow120_checked
  · exact seedRow121_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
