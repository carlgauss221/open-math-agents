import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow140 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨140, by decide +kernel⟩

private theorem seedRow140_part0 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow140).drop 0).take 4).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow140) = true := by
  decide +kernel

private theorem seedRow140_part1 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow140).drop 4).take 3).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow140) = true := by
  decide +kernel

private theorem seedRow140_part2 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow140).drop 7).take 8).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow140) = true := by
  decide +kernel

private theorem seedRow140_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow140 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow140).drop 0).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow140) = true
  refine all_of_verified_fourth_slice seedRow140_part0 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow140).drop 4).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow140) = true
  refine all_of_verified_fourth_slice seedRow140_part1 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow140).drop 7).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow140) = true
  refine all_of_verified_fourth_slice seedRow140_part2 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow140).drop 15).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow140) = true
  decide +kernel

private def seedRow141 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨141, by decide +kernel⟩

private theorem seedRow141_part0 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow141).drop 0).take 4).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow141) = true := by
  decide +kernel

private theorem seedRow141_part1 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow141).drop 4).take 3).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow141) = true := by
  decide +kernel

private theorem seedRow141_part2 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow141).drop 7).take 9).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow141) = true := by
  decide +kernel

private theorem seedRow141_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow141 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow141).drop 0).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow141) = true
  refine all_of_verified_fourth_slice seedRow141_part0 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow141).drop 4).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow141) = true
  refine all_of_verified_fourth_slice seedRow141_part1 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow141).drop 7).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow141) = true
  refine all_of_verified_fourth_slice seedRow141_part2 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow141).drop 16).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow141) = true
  decide +kernel

theorem secondFarther_suffix_slice_025 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 140).take 2).all (fullHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow140_checked
  · exact seedRow141_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
