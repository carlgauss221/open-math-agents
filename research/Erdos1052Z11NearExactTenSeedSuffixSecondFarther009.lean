import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow60 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨60, by decide +kernel⟩

private theorem seedRow60_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow60 = true := by
  decide +kernel

private def seedRow61 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨61, by decide +kernel⟩

private theorem seedRow61_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow61 = true := by
  decide +kernel

private def seedRow62 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨62, by decide +kernel⟩

private theorem seedRow62_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow62 = true := by
  decide +kernel

private def seedRow63 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨63, by decide +kernel⟩

private theorem seedRow63_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow63 = true := by
  decide +kernel

private def seedRow64 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨64, by decide +kernel⟩

private theorem seedRow64_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow64 = true := by
  decide +kernel

private def seedRow65 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨65, by decide +kernel⟩

private theorem seedRow65_part0 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow65).drop 0).take 2).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow65) = true := by
  decide +kernel

private theorem seedRow65_part1 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow65).drop 2).take 4).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow65) = true := by
  decide +kernel

private theorem seedRow65_part2 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow65).drop 6).take 10).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow65) = true := by
  decide +kernel

private theorem seedRow65_part3 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow65).drop 16).take 1).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow65) = true := by
  decide +kernel

private theorem seedRow65_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow65 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow65).drop 0).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow65) = true
  refine all_of_verified_fourth_slice seedRow65_part0 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow65).drop 2).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow65) = true
  refine all_of_verified_fourth_slice seedRow65_part1 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow65).drop 6).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow65) = true
  refine all_of_verified_fourth_slice seedRow65_part2 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow65).drop 16).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow65) = true
  refine all_of_verified_fourth_slice seedRow65_part3 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow65).drop 17).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow65) = true
  decide +kernel

theorem secondFarther_suffix_slice_009 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 60).take 6).all (fullHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow60_checked
  · exact seedRow61_checked
  · exact seedRow62_checked
  · exact seedRow63_checked
  · exact seedRow64_checked
  · exact seedRow65_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
