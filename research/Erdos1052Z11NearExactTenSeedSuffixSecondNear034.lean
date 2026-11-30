import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow230 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨230, by decide +kernel⟩

private theorem seedRow230_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow230 = true := by
  decide +kernel

private def seedRow231 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨231, by decide +kernel⟩

private theorem seedRow231_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow231 = true := by
  decide +kernel

private def seedRow232 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨232, by decide +kernel⟩

private theorem seedRow232_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow232 = true := by
  decide +kernel

private def seedRow233 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨233, by decide +kernel⟩

private theorem seedRow233_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow233).drop 0).take 4).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow233) = true := by
  decide +kernel

private theorem seedRow233_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow233).drop 4).take 4).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow233) = true := by
  decide +kernel

private theorem seedRow233_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow233).drop 8).take 8).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow233) = true := by
  decide +kernel

private theorem seedRow233_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow233 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow233).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow233) = true
  refine all_of_verified_fourth_slice seedRow233_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow233).drop 4).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow233) = true
  refine all_of_verified_fourth_slice seedRow233_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow233).drop 8).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow233) = true
  refine all_of_verified_fourth_slice seedRow233_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow233).drop 16).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow233) = true
  decide +kernel

theorem secondNear_suffix_slice_034 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 230).take 4).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow230_checked
  · exact seedRow231_checked
  · exact seedRow232_checked
  · exact seedRow233_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
