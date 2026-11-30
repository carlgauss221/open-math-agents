import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow383 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨383, by decide +kernel⟩

private theorem seedRow383_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow383 = true := by
  decide +kernel

private def seedRow384 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨384, by decide +kernel⟩

private theorem seedRow384_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow384 = true := by
  decide +kernel

private def seedRow385 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨385, by decide +kernel⟩

private theorem seedRow385_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow385 = true := by
  decide +kernel

private def seedRow386 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨386, by decide +kernel⟩

private theorem seedRow386_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow386 = true := by
  decide +kernel

private def seedRow387 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨387, by decide +kernel⟩

private theorem seedRow387_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow387).drop 0).take 5).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow387) = true := by
  decide +kernel

private theorem seedRow387_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow387).drop 5).take 9).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow387) = true := by
  decide +kernel

private theorem seedRow387_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow387).drop 14).take 3).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow387) = true := by
  decide +kernel

private theorem seedRow387_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow387 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow387).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow387) = true
  refine all_of_verified_fourth_slice seedRow387_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow387).drop 5).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow387) = true
  refine all_of_verified_fourth_slice seedRow387_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow387).drop 14).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow387) = true
  refine all_of_verified_fourth_slice seedRow387_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow387).drop 17).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow387) = true
  decide +kernel

private def seedRow388 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨388, by decide +kernel⟩

private theorem seedRow388_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow388).drop 0).take 4).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow388) = true := by
  decide +kernel

private theorem seedRow388_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow388).drop 4).take 9).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow388) = true := by
  decide +kernel

private theorem seedRow388_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow388).drop 13).take 3).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow388) = true := by
  decide +kernel

private theorem seedRow388_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow388 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow388).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow388) = true
  refine all_of_verified_fourth_slice seedRow388_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow388).drop 4).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow388) = true
  refine all_of_verified_fourth_slice seedRow388_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow388).drop 13).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow388) = true
  refine all_of_verified_fourth_slice seedRow388_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow388).drop 16).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow388) = true
  decide +kernel

private def seedRow389 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨389, by decide +kernel⟩

private theorem seedRow389_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow389 = true := by
  decide +kernel

private def seedRow390 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨390, by decide +kernel⟩

private theorem seedRow390_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow390 = true := by
  decide +kernel

theorem secondNear_suffix_slice_053 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 383).take 8).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow383_checked
  · exact seedRow384_checked
  · exact seedRow385_checked
  · exact seedRow386_checked
  · exact seedRow387_checked
  · exact seedRow388_checked
  · exact seedRow389_checked
  · exact seedRow390_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
