import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow66 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨66, by decide +kernel⟩

private theorem seedRow66_part0 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow66).drop 0).take 3).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow66) = true := by
  decide +kernel

private theorem seedRow66_part1 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow66).drop 3).take 3).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow66) = true := by
  decide +kernel

private theorem seedRow66_part2 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow66).drop 6).take 7).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow66) = true := by
  decide +kernel

private theorem seedRow66_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow66 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow66).drop 0).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow66) = true
  refine all_of_verified_fourth_slice seedRow66_part0 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow66).drop 3).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow66) = true
  refine all_of_verified_fourth_slice seedRow66_part1 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow66).drop 6).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow66) = true
  refine all_of_verified_fourth_slice seedRow66_part2 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow66).drop 13).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow66) = true
  decide +kernel

private def seedRow67 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨67, by decide +kernel⟩

private theorem seedRow67_part0 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow67).drop 0).take 3).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow67) = true := by
  decide +kernel

private theorem seedRow67_part1 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow67).drop 3).take 3).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow67) = true := by
  decide +kernel

private theorem seedRow67_part2 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow67).drop 6).take 6).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow67) = true := by
  decide +kernel

private theorem seedRow67_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow67 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow67).drop 0).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow67) = true
  refine all_of_verified_fourth_slice seedRow67_part0 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow67).drop 3).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow67) = true
  refine all_of_verified_fourth_slice seedRow67_part1 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow67).drop 6).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow67) = true
  refine all_of_verified_fourth_slice seedRow67_part2 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow67).drop 12).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow67) = true
  decide +kernel

theorem secondFarther_suffix_slice_010 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 66).take 2).all (fullHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow66_checked
  · exact seedRow67_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
