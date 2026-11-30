import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow19 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨19, by decide +kernel⟩

private theorem seedRow19_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow19 = true := by
  decide +kernel

private def seedRow20 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨20, by decide +kernel⟩

private theorem seedRow20_part0 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow20).drop 0).take 5).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow20) = true := by
  decide +kernel

private theorem seedRow20_part1 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow20).drop 5).take 10).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow20) = true := by
  decide +kernel

private theorem seedRow20_part2 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow20).drop 15).take 1).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow20) = true := by
  decide +kernel

private theorem seedRow20_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow20 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow20).drop 0).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow20) = true
  refine all_of_verified_fourth_slice seedRow20_part0 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow20).drop 5).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow20) = true
  refine all_of_verified_fourth_slice seedRow20_part1 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow20).drop 15).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow20) = true
  refine all_of_verified_fourth_slice seedRow20_part2 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow20).drop 16).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow20) = true
  decide +kernel

private def seedRow21 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨21, by decide +kernel⟩

private theorem seedRow21_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow21 = true := by
  decide +kernel

private def seedRow22 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨22, by decide +kernel⟩

private theorem seedRow22_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow22 = true := by
  decide +kernel

private def seedRow23 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨23, by decide +kernel⟩

private theorem seedRow23_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow23 = true := by
  decide +kernel

theorem secondFarther_suffix_slice_004 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 19).take 5).all (fullHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow19_checked
  · exact seedRow20_checked
  · exact seedRow21_checked
  · exact seedRow22_checked
  · exact seedRow23_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
