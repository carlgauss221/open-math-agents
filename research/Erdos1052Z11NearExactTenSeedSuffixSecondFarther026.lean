import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow142 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨142, by decide +kernel⟩

private theorem seedRow142_part0 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow142).drop 0).take 3).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow142) = true := by
  decide +kernel

private theorem seedRow142_part1 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow142).drop 3).take 5).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow142) = true := by
  decide +kernel

private theorem seedRow142_part2 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow142).drop 8).take 4).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow142) = true := by
  decide +kernel

private theorem seedRow142_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow142 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow142).drop 0).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow142) = true
  refine all_of_verified_fourth_slice seedRow142_part0 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow142).drop 3).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow142) = true
  refine all_of_verified_fourth_slice seedRow142_part1 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow142).drop 8).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow142) = true
  refine all_of_verified_fourth_slice seedRow142_part2 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow142).drop 12).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow142) = true
  decide +kernel

private def seedRow143 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨143, by decide +kernel⟩

private theorem seedRow143_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow143 = true := by
  decide +kernel

private def seedRow144 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨144, by decide +kernel⟩

private theorem seedRow144_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow144 = true := by
  decide +kernel

private def seedRow145 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨145, by decide +kernel⟩

private theorem seedRow145_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow145 = true := by
  decide +kernel

private def seedRow146 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨146, by decide +kernel⟩

private theorem seedRow146_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow146 = true := by
  decide +kernel

private def seedRow147 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨147, by decide +kernel⟩

private theorem seedRow147_part0 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow147).drop 0).take 3).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow147) = true := by
  decide +kernel

private theorem seedRow147_part1 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow147).drop 3).take 5).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow147) = true := by
  decide +kernel

private theorem seedRow147_part2 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow147).drop 8).take 7).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow147) = true := by
  decide +kernel

private theorem seedRow147_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow147 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow147).drop 0).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow147) = true
  refine all_of_verified_fourth_slice seedRow147_part0 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow147).drop 3).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow147) = true
  refine all_of_verified_fourth_slice seedRow147_part1 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow147).drop 8).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow147) = true
  refine all_of_verified_fourth_slice seedRow147_part2 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow147).drop 15).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow147) = true
  decide +kernel

theorem secondFarther_suffix_slice_026 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 142).take 6).all (fullHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow142_checked
  · exact seedRow143_checked
  · exact seedRow144_checked
  · exact seedRow145_checked
  · exact seedRow146_checked
  · exact seedRow147_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
