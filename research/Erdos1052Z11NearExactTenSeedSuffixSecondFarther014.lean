import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow78 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨78, by decide +kernel⟩

private theorem seedRow78_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow78 = true := by
  decide +kernel

private def seedRow79 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨79, by decide +kernel⟩

private theorem seedRow79_part0 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow79).drop 0).take 4).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow79) = true := by
  decide +kernel

private theorem seedRow79_part1 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow79).drop 4).take 11).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow79) = true := by
  decide +kernel

private theorem seedRow79_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow79 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow79).drop 0).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow79) = true
  refine all_of_verified_fourth_slice seedRow79_part0 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow79).drop 4).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow79) = true
  refine all_of_verified_fourth_slice seedRow79_part1 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow79).drop 15).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow79) = true
  decide +kernel

private def seedRow80 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨80, by decide +kernel⟩

private theorem seedRow80_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow80 = true := by
  decide +kernel

private def seedRow81 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨81, by decide +kernel⟩

private theorem seedRow81_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow81 = true := by
  decide +kernel

private def seedRow82 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨82, by decide +kernel⟩

private theorem seedRow82_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow82 = true := by
  decide +kernel

theorem secondFarther_suffix_slice_014 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 78).take 5).all (fullHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow78_checked
  · exact seedRow79_checked
  · exact seedRow80_checked
  · exact seedRow81_checked
  · exact seedRow82_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
