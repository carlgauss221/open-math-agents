import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow135 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨135, by decide +kernel⟩

private theorem seedRow135_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow135 = true := by
  decide +kernel

private def seedRow136 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨136, by decide +kernel⟩

private theorem seedRow136_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow136 = true := by
  decide +kernel

private def seedRow137 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨137, by decide +kernel⟩

private theorem seedRow137_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow137 = true := by
  decide +kernel

private def seedRow138 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨138, by decide +kernel⟩

private theorem seedRow138_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow138 = true := by
  decide +kernel

private def seedRow139 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨139, by decide +kernel⟩

private theorem seedRow139_part0 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow139).drop 0).take 3).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow139) = true := by
  decide +kernel

private theorem seedRow139_part1 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow139).drop 3).take 4).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow139) = true := by
  decide +kernel

private theorem seedRow139_part2 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow139).drop 7).take 5).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow139) = true := by
  decide +kernel

private theorem seedRow139_part3 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow139).drop 12).take 7).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow139) = true := by
  decide +kernel

private theorem seedRow139_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow139 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow139).drop 0).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow139) = true
  refine all_of_verified_fourth_slice seedRow139_part0 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow139).drop 3).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow139) = true
  refine all_of_verified_fourth_slice seedRow139_part1 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow139).drop 7).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow139) = true
  refine all_of_verified_fourth_slice seedRow139_part2 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow139).drop 12).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow139) = true
  refine all_of_verified_fourth_slice seedRow139_part3 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow139).drop 19).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow139) = true
  decide +kernel

theorem secondFarther_suffix_slice_024 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 135).take 5).all (fullHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow135_checked
  · exact seedRow136_checked
  · exact seedRow137_checked
  · exact seedRow138_checked
  · exact seedRow139_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
