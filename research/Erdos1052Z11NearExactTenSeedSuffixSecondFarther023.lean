import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow132 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨132, by decide +kernel⟩

private theorem seedRow132_part0 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow132).drop 0).take 3).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow132) = true := by
  decide +kernel

private theorem seedRow132_part1 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow132).drop 3).take 4).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow132) = true := by
  decide +kernel

private theorem seedRow132_part2 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow132).drop 7).take 10).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow132) = true := by
  decide +kernel

private theorem seedRow132_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow132 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow132).drop 0).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow132) = true
  refine all_of_verified_fourth_slice seedRow132_part0 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow132).drop 3).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow132) = true
  refine all_of_verified_fourth_slice seedRow132_part1 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow132).drop 7).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow132) = true
  refine all_of_verified_fourth_slice seedRow132_part2 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow132).drop 17).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow132) = true
  decide +kernel

private def seedRow133 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨133, by decide +kernel⟩

private theorem seedRow133_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow133 = true := by
  decide +kernel

private def seedRow134 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨134, by decide +kernel⟩

private theorem seedRow134_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow134 = true := by
  decide +kernel

theorem secondFarther_suffix_slice_023 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 132).take 3).all (fullHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow132_checked
  · exact seedRow133_checked
  · exact seedRow134_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
