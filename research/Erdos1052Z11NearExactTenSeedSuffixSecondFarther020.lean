import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow126 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨126, by decide +kernel⟩

private theorem seedRow126_part0 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow126).drop 0).take 5).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow126) = true := by
  decide +kernel

private theorem seedRow126_part1 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow126).drop 5).take 8).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow126) = true := by
  decide +kernel

private theorem seedRow126_part2 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow126).drop 13).take 2).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow126) = true := by
  decide +kernel

private theorem seedRow126_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow126 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow126).drop 0).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow126) = true
  refine all_of_verified_fourth_slice seedRow126_part0 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow126).drop 5).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow126) = true
  refine all_of_verified_fourth_slice seedRow126_part1 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow126).drop 13).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow126) = true
  refine all_of_verified_fourth_slice seedRow126_part2 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow126).drop 15).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow126) = true
  decide +kernel

private def seedRow127 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨127, by decide +kernel⟩

private theorem seedRow127_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow127 = true := by
  decide +kernel

theorem secondFarther_suffix_slice_020 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 126).take 2).all (fullHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow126_checked
  · exact seedRow127_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
