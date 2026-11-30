import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow99 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨99, by decide +kernel⟩

private theorem seedRow99_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow99 = true := by
  decide +kernel

private def seedRow100 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨100, by decide +kernel⟩

private theorem seedRow100_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow100).drop 0).take 3).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow100) = true := by
  decide +kernel

private theorem seedRow100_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow100).drop 3).take 8).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow100) = true := by
  decide +kernel

private theorem seedRow100_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow100 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow100).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow100) = true
  refine all_of_verified_fourth_slice seedRow100_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow100).drop 3).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow100) = true
  refine all_of_verified_fourth_slice seedRow100_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow100).drop 11).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow100) = true
  decide +kernel

private def seedRow101 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨101, by decide +kernel⟩

private theorem seedRow101_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow101 = true := by
  decide +kernel

private def seedRow102 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨102, by decide +kernel⟩

private theorem seedRow102_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow102 = true := by
  decide +kernel

private def seedRow103 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨103, by decide +kernel⟩

private theorem seedRow103_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow103 = true := by
  decide +kernel

private def seedRow104 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨104, by decide +kernel⟩

private theorem seedRow104_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow104 = true := by
  decide +kernel

private def seedRow105 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨105, by decide +kernel⟩

private theorem seedRow105_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow105 = true := by
  decide +kernel

theorem secondNear_suffix_slice_018 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 99).take 7).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow99_checked
  · exact seedRow100_checked
  · exact seedRow101_checked
  · exact seedRow102_checked
  · exact seedRow103_checked
  · exact seedRow104_checked
  · exact seedRow105_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
