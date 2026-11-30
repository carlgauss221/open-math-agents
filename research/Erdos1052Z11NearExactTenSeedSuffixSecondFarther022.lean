import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow130 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨130, by decide +kernel⟩

private theorem seedRow130_part0 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow130).drop 0).take 4).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow130) = true := by
  decide +kernel

private theorem seedRow130_part1 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow130).drop 4).take 6).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow130) = true := by
  decide +kernel

private theorem seedRow130_part2 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow130).drop 10).take 8).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow130) = true := by
  decide +kernel

private theorem seedRow130_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow130 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow130).drop 0).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow130) = true
  refine all_of_verified_fourth_slice seedRow130_part0 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow130).drop 4).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow130) = true
  refine all_of_verified_fourth_slice seedRow130_part1 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow130).drop 10).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow130) = true
  refine all_of_verified_fourth_slice seedRow130_part2 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow130).drop 18).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow130) = true
  decide +kernel

private def seedRow131 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨131, by decide +kernel⟩

private theorem seedRow131_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow131 = true := by
  decide +kernel

theorem secondFarther_suffix_slice_022 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 130).take 2).all (fullHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow130_checked
  · exact seedRow131_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
