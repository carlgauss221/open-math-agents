import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow97 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨97, by decide +kernel⟩

private theorem seedRow97_part0 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow97).drop 0).take 3).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow97) = true := by
  decide +kernel

private theorem seedRow97_part1 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow97).drop 3).take 2).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow97) = true := by
  decide +kernel

private theorem seedRow97_part2 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow97).drop 5).take 3).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow97) = true := by
  decide +kernel

private theorem seedRow97_part3 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow97).drop 8).take 7).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow97) = true := by
  decide +kernel

private theorem seedRow97_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow97 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow97).drop 0).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow97) = true
  refine all_of_verified_fourth_slice seedRow97_part0 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow97).drop 3).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow97) = true
  refine all_of_verified_fourth_slice seedRow97_part1 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow97).drop 5).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow97) = true
  refine all_of_verified_fourth_slice seedRow97_part2 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow97).drop 8).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow97) = true
  refine all_of_verified_fourth_slice seedRow97_part3 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow97).drop 15).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow97) = true
  decide +kernel

private def seedRow98 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨98, by decide +kernel⟩

private theorem seedRow98_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow98 = true := by
  decide +kernel

private def seedRow99 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨99, by decide +kernel⟩

private theorem seedRow99_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow99 = true := by
  decide +kernel

private def seedRow100 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨100, by decide +kernel⟩

private theorem seedRow100_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow100 = true := by
  decide +kernel

theorem secondFarther_suffix_slice_017 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 97).take 4).all (fullHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow97_checked
  · exact seedRow98_checked
  · exact seedRow99_checked
  · exact seedRow100_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
