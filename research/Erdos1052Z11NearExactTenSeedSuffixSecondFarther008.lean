import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow55 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨55, by decide +kernel⟩

private theorem seedRow55_part0 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow55).drop 0).take 4).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow55) = true := by
  decide +kernel

private theorem seedRow55_part1 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow55).drop 4).take 9).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow55) = true := by
  decide +kernel

private theorem seedRow55_part2 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow55).drop 13).take 3).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow55) = true := by
  decide +kernel

private theorem seedRow55_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow55 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow55).drop 0).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow55) = true
  refine all_of_verified_fourth_slice seedRow55_part0 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow55).drop 4).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow55) = true
  refine all_of_verified_fourth_slice seedRow55_part1 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow55).drop 13).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow55) = true
  refine all_of_verified_fourth_slice seedRow55_part2 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow55).drop 16).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow55) = true
  decide +kernel

private def seedRow56 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨56, by decide +kernel⟩

private theorem seedRow56_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow56 = true := by
  decide +kernel

private def seedRow57 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨57, by decide +kernel⟩

private theorem seedRow57_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow57 = true := by
  decide +kernel

private def seedRow58 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨58, by decide +kernel⟩

private theorem seedRow58_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow58 = true := by
  decide +kernel

private def seedRow59 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨59, by decide +kernel⟩

private theorem seedRow59_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow59 = true := by
  decide +kernel

theorem secondFarther_suffix_slice_008 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 55).take 5).all (fullHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow55_checked
  · exact seedRow56_checked
  · exact seedRow57_checked
  · exact seedRow58_checked
  · exact seedRow59_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
