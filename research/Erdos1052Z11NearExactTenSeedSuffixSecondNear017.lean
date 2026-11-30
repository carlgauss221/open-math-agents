import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow95 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨95, by decide +kernel⟩

private theorem seedRow95_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow95).drop 0).take 4).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow95) = true := by
  decide +kernel

private theorem seedRow95_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow95).drop 4).take 5).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow95) = true := by
  decide +kernel

private theorem seedRow95_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow95).drop 9).take 5).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow95) = true := by
  decide +kernel

private theorem seedRow95_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow95 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow95).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow95) = true
  refine all_of_verified_fourth_slice seedRow95_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow95).drop 4).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow95) = true
  refine all_of_verified_fourth_slice seedRow95_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow95).drop 9).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow95) = true
  refine all_of_verified_fourth_slice seedRow95_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow95).drop 14).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow95) = true
  decide +kernel

private def seedRow96 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨96, by decide +kernel⟩

private theorem seedRow96_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow96 = true := by
  decide +kernel

private def seedRow97 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨97, by decide +kernel⟩

private theorem seedRow97_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow97 = true := by
  decide +kernel

private def seedRow98 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨98, by decide +kernel⟩

private theorem seedRow98_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow98 = true := by
  decide +kernel

theorem secondNear_suffix_slice_017 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 95).take 4).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow95_checked
  · exact seedRow96_checked
  · exact seedRow97_checked
  · exact seedRow98_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
