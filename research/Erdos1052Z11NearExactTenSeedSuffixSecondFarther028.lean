import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow163 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨163, by decide +kernel⟩

private theorem seedRow163_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow163 = true := by
  decide +kernel

private def seedRow164 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨164, by decide +kernel⟩

private theorem seedRow164_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow164 = true := by
  decide +kernel

private def seedRow165 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨165, by decide +kernel⟩

private theorem seedRow165_part0 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow165).drop 0).take 6).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow165) = true := by
  decide +kernel

private theorem seedRow165_part1 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow165).drop 6).take 7).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow165) = true := by
  decide +kernel

private theorem seedRow165_part2 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow165).drop 13).take 5).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow165) = true := by
  decide +kernel

private theorem seedRow165_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow165 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow165).drop 0).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow165) = true
  refine all_of_verified_fourth_slice seedRow165_part0 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow165).drop 6).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow165) = true
  refine all_of_verified_fourth_slice seedRow165_part1 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow165).drop 13).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow165) = true
  refine all_of_verified_fourth_slice seedRow165_part2 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow165).drop 18).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow165) = true
  decide +kernel

private def seedRow166 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨166, by decide +kernel⟩

private theorem seedRow166_part0 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow166).drop 0).take 5).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow166) = true := by
  decide +kernel

private theorem seedRow166_part1 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow166).drop 5).take 9).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow166) = true := by
  decide +kernel

private theorem seedRow166_part2 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow166).drop 14).take 1).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow166) = true := by
  decide +kernel

private theorem seedRow166_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow166 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow166).drop 0).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow166) = true
  refine all_of_verified_fourth_slice seedRow166_part0 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow166).drop 5).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow166) = true
  refine all_of_verified_fourth_slice seedRow166_part1 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow166).drop 14).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow166) = true
  refine all_of_verified_fourth_slice seedRow166_part2 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow166).drop 15).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow166) = true
  decide +kernel

theorem secondFarther_suffix_slice_028 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 163).take 4).all (fullHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow163_checked
  · exact seedRow164_checked
  · exact seedRow165_checked
  · exact seedRow166_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
