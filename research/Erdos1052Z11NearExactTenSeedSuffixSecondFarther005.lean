import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow24 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨24, by decide +kernel⟩

private theorem seedRow24_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow24 = true := by
  decide +kernel

private def seedRow25 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨25, by decide +kernel⟩

private theorem seedRow25_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow25 = true := by
  decide +kernel

private def seedRow26 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨26, by decide +kernel⟩

private theorem seedRow26_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow26 = true := by
  decide +kernel

private def seedRow27 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨27, by decide +kernel⟩

private theorem seedRow27_part0 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow27).drop 0).take 4).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow27) = true := by
  decide +kernel

private theorem seedRow27_part1 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow27).drop 4).take 3).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow27) = true := by
  decide +kernel

private theorem seedRow27_part2 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow27).drop 7).take 8).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow27) = true := by
  decide +kernel

private theorem seedRow27_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow27 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow27).drop 0).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow27) = true
  refine all_of_verified_fourth_slice seedRow27_part0 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow27).drop 4).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow27) = true
  refine all_of_verified_fourth_slice seedRow27_part1 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow27).drop 7).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow27) = true
  refine all_of_verified_fourth_slice seedRow27_part2 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow27).drop 15).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow27) = true
  decide +kernel

private def seedRow28 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨28, by decide +kernel⟩

private theorem seedRow28_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow28 = true := by
  decide +kernel

theorem secondFarther_suffix_slice_005 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 24).take 5).all (fullHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow24_checked
  · exact seedRow25_checked
  · exact seedRow26_checked
  · exact seedRow27_checked
  · exact seedRow28_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
