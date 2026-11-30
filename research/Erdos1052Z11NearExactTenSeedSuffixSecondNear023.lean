import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow127 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨127, by decide +kernel⟩

private theorem seedRow127_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow127 = true := by
  decide +kernel

private def seedRow128 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨128, by decide +kernel⟩

private theorem seedRow128_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow128 = true := by
  decide +kernel

private def seedRow129 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨129, by decide +kernel⟩

private theorem seedRow129_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow129 = true := by
  decide +kernel

private def seedRow130 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨130, by decide +kernel⟩

private theorem seedRow130_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow130 = true := by
  decide +kernel

private def seedRow131 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨131, by decide +kernel⟩

private theorem seedRow131_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow131 = true := by
  decide +kernel

private def seedRow132 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨132, by decide +kernel⟩

private theorem seedRow132_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow132 = true := by
  decide +kernel

private def seedRow133 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨133, by decide +kernel⟩

private theorem seedRow133_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow133).drop 0).take 1).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow133) = true := by
  decide +kernel

private theorem seedRow133_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow133).drop 1).take 3).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow133) = true := by
  decide +kernel

private theorem seedRow133_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow133).drop 4).take 11).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow133) = true := by
  decide +kernel

private theorem seedRow133_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow133 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow133).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow133) = true
  refine all_of_verified_fourth_slice seedRow133_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow133).drop 1).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow133) = true
  refine all_of_verified_fourth_slice seedRow133_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow133).drop 4).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow133) = true
  refine all_of_verified_fourth_slice seedRow133_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow133).drop 15).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow133) = true
  decide +kernel

private def seedRow134 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨134, by decide +kernel⟩

private theorem seedRow134_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow134 = true := by
  decide +kernel

theorem secondNear_suffix_slice_023 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 127).take 8).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow127_checked
  · exact seedRow128_checked
  · exact seedRow129_checked
  · exact seedRow130_checked
  · exact seedRow131_checked
  · exact seedRow132_checked
  · exact seedRow133_checked
  · exact seedRow134_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
