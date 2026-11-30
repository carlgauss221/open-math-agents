import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow191 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨191, by decide +kernel⟩

private theorem seedRow191_part0 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow191).drop 0).take 3).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow191) = true := by
  decide +kernel

private theorem seedRow191_part1 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow191).drop 3).take 8).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow191) = true := by
  decide +kernel

private theorem seedRow191_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow191 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow191).drop 0).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow191) = true
  refine all_of_verified_fourth_slice seedRow191_part0 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow191).drop 3).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow191) = true
  refine all_of_verified_fourth_slice seedRow191_part1 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow191).drop 11).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow191) = true
  decide +kernel

private def seedRow192 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨192, by decide +kernel⟩

private theorem seedRow192_part0 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow192).drop 0).take 2).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow192) = true := by
  decide +kernel

private theorem seedRow192_part1 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow192).drop 2).take 7).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow192) = true := by
  decide +kernel

private theorem seedRow192_part2 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow192).drop 9).take 2).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow192) = true := by
  decide +kernel

private theorem seedRow192_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow192 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow192).drop 0).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow192) = true
  refine all_of_verified_fourth_slice seedRow192_part0 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow192).drop 2).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow192) = true
  refine all_of_verified_fourth_slice seedRow192_part1 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow192).drop 9).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow192) = true
  refine all_of_verified_fourth_slice seedRow192_part2 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow192).drop 11).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow192) = true
  decide +kernel

private def seedRow193 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨193, by decide +kernel⟩

private theorem seedRow193_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow193 = true := by
  decide +kernel

private def seedRow194 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨194, by decide +kernel⟩

private theorem seedRow194_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow194 = true := by
  decide +kernel

private def seedRow195 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨195, by decide +kernel⟩

private theorem seedRow195_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow195 = true := by
  decide +kernel

private def seedRow196 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨196, by decide +kernel⟩

private theorem seedRow196_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow196 = true := by
  decide +kernel

theorem secondFarther_suffix_slice_031 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 191).take 6).all (fullHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow191_checked
  · exact seedRow192_checked
  · exact seedRow193_checked
  · exact seedRow194_checked
  · exact seedRow195_checked
  · exact seedRow196_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
