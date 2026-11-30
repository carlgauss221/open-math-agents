import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow68 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨68, by decide +kernel⟩

private theorem seedRow68_part0 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow68).drop 0).take 4).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow68) = true := by
  decide +kernel

private theorem seedRow68_part1 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow68).drop 4).take 5).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow68) = true := by
  decide +kernel

private theorem seedRow68_part2 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow68).drop 9).take 2).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow68) = true := by
  decide +kernel

private theorem seedRow68_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow68 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow68).drop 0).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow68) = true
  refine all_of_verified_fourth_slice seedRow68_part0 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow68).drop 4).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow68) = true
  refine all_of_verified_fourth_slice seedRow68_part1 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow68).drop 9).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow68) = true
  refine all_of_verified_fourth_slice seedRow68_part2 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow68).drop 11).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow68) = true
  decide +kernel

private def seedRow69 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨69, by decide +kernel⟩

private theorem seedRow69_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow69 = true := by
  decide +kernel

private def seedRow70 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨70, by decide +kernel⟩

private theorem seedRow70_part0 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow70).drop 0).take 4).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow70) = true := by
  decide +kernel

private theorem seedRow70_part1 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow70).drop 4).take 3).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow70) = true := by
  decide +kernel

private theorem seedRow70_part2 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow70).drop 7).take 6).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow70) = true := by
  decide +kernel

private theorem seedRow70_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow70 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow70).drop 0).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow70) = true
  refine all_of_verified_fourth_slice seedRow70_part0 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow70).drop 4).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow70) = true
  refine all_of_verified_fourth_slice seedRow70_part1 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow70).drop 7).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow70) = true
  refine all_of_verified_fourth_slice seedRow70_part2 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow70).drop 13).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow70) = true
  decide +kernel

theorem secondFarther_suffix_slice_011 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 68).take 3).all (fullHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow68_checked
  · exact seedRow69_checked
  · exact seedRow70_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
