import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow83 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨83, by decide +kernel⟩

private theorem seedRow83_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow83).drop 0).take 3).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow83) = true := by
  decide +kernel

private theorem seedRow83_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow83).drop 3).take 6).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow83) = true := by
  decide +kernel

private theorem seedRow83_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow83).drop 9).take 7).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow83) = true := by
  decide +kernel

private theorem seedRow83_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow83 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow83).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow83) = true
  refine all_of_verified_fourth_slice seedRow83_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow83).drop 3).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow83) = true
  refine all_of_verified_fourth_slice seedRow83_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow83).drop 9).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow83) = true
  refine all_of_verified_fourth_slice seedRow83_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow83).drop 16).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow83) = true
  decide +kernel

private def seedRow84 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨84, by decide +kernel⟩

private theorem seedRow84_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow84 = true := by
  decide +kernel

private def seedRow85 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨85, by decide +kernel⟩

private theorem seedRow85_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow85 = true := by
  decide +kernel

private def seedRow86 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨86, by decide +kernel⟩

private theorem seedRow86_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow86).drop 0).take 3).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow86) = true := by
  decide +kernel

private theorem seedRow86_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow86).drop 3).take 10).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow86) = true := by
  decide +kernel

private theorem seedRow86_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow86).drop 13).take 1).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow86) = true := by
  decide +kernel

private theorem seedRow86_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow86 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow86).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow86) = true
  refine all_of_verified_fourth_slice seedRow86_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow86).drop 3).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow86) = true
  refine all_of_verified_fourth_slice seedRow86_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow86).drop 13).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow86) = true
  refine all_of_verified_fourth_slice seedRow86_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow86).drop 14).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow86) = true
  decide +kernel

theorem secondNear_suffix_slice_014 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 83).take 4).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow83_checked
  · exact seedRow84_checked
  · exact seedRow85_checked
  · exact seedRow86_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
