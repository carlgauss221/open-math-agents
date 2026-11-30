import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow76 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨76, by decide +kernel⟩

private theorem seedRow76_part0 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow76).drop 0).take 3).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow76) = true := by
  decide +kernel

private theorem seedRow76_part1 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow76).drop 3).take 4).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow76) = true := by
  decide +kernel

private theorem seedRow76_part2 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow76).drop 7).take 11).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow76) = true := by
  decide +kernel

private theorem seedRow76_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow76 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow76).drop 0).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow76) = true
  refine all_of_verified_fourth_slice seedRow76_part0 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow76).drop 3).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow76) = true
  refine all_of_verified_fourth_slice seedRow76_part1 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow76).drop 7).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow76) = true
  refine all_of_verified_fourth_slice seedRow76_part2 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow76).drop 18).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow76) = true
  decide +kernel

private def seedRow77 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨77, by decide +kernel⟩

private theorem seedRow77_part0 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow77).drop 0).take 3).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow77) = true := by
  decide +kernel

private theorem seedRow77_part1 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow77).drop 3).take 4).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow77) = true := by
  decide +kernel

private theorem seedRow77_part2 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow77).drop 7).take 9).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow77) = true := by
  decide +kernel

private theorem seedRow77_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow77 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow77).drop 0).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow77) = true
  refine all_of_verified_fourth_slice seedRow77_part0 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow77).drop 3).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow77) = true
  refine all_of_verified_fourth_slice seedRow77_part1 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow77).drop 7).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow77) = true
  refine all_of_verified_fourth_slice seedRow77_part2 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow77).drop 16).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow77) = true
  decide +kernel

theorem secondFarther_suffix_slice_013 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 76).take 2).all (fullHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow76_checked
  · exact seedRow77_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
