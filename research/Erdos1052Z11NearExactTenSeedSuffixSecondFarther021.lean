import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow128 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨128, by decide +kernel⟩

private theorem seedRow128_part0 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow128).drop 0).take 2).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow128) = true := by
  decide +kernel

private theorem seedRow128_part1 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow128).drop 2).take 3).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow128) = true := by
  decide +kernel

private theorem seedRow128_part2 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow128).drop 5).take 7).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow128) = true := by
  decide +kernel

private theorem seedRow128_part3 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow128).drop 12).take 2).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow128) = true := by
  decide +kernel

private theorem seedRow128_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow128 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow128).drop 0).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow128) = true
  refine all_of_verified_fourth_slice seedRow128_part0 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow128).drop 2).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow128) = true
  refine all_of_verified_fourth_slice seedRow128_part1 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow128).drop 5).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow128) = true
  refine all_of_verified_fourth_slice seedRow128_part2 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow128).drop 12).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow128) = true
  refine all_of_verified_fourth_slice seedRow128_part3 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow128).drop 14).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow128) = true
  decide +kernel

private def seedRow129 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨129, by decide +kernel⟩

private theorem seedRow129_part0 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow129).drop 0).take 6).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow129) = true := by
  decide +kernel

private theorem seedRow129_part1 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow129).drop 6).take 5).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow129) = true := by
  decide +kernel

private theorem seedRow129_part2 :
    (((seedFourthList 57541523968855453 40509232342592651263 seedRow129).drop 11).take 8).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow129) = true := by
  decide +kernel

private theorem seedRow129_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow129 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow129).drop 0).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow129) = true
  refine all_of_verified_fourth_slice seedRow129_part0 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow129).drop 6).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow129) = true
  refine all_of_verified_fourth_slice seedRow129_part1 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow129).drop 11).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow129) = true
  refine all_of_verified_fourth_slice seedRow129_part2 ?_
  change ((seedFourthList 57541523968855453 40509232342592651263 seedRow129).drop 19).all (seedFourthTest 57541523968855453 40509232342592651263 seedRow129) = true
  decide +kernel

theorem secondFarther_suffix_slice_021 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 128).take 2).all (fullHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow128_checked
  · exact seedRow129_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
