import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow110 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨110, by decide +kernel⟩

private theorem seedRow110_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow110 = true := by
  decide +kernel

private def seedRow111 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨111, by decide +kernel⟩

private theorem seedRow111_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow111).drop 0).take 3).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow111) = true := by
  decide +kernel

private theorem seedRow111_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow111).drop 3).take 7).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow111) = true := by
  decide +kernel

private theorem seedRow111_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow111).drop 10).take 6).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow111) = true := by
  decide +kernel

private theorem seedRow111_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow111 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow111).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow111) = true
  refine all_of_verified_fourth_slice seedRow111_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow111).drop 3).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow111) = true
  refine all_of_verified_fourth_slice seedRow111_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow111).drop 10).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow111) = true
  refine all_of_verified_fourth_slice seedRow111_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow111).drop 16).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow111) = true
  decide +kernel

private def seedRow112 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨112, by decide +kernel⟩

private theorem seedRow112_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow112 = true := by
  decide +kernel

private def seedRow113 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨113, by decide +kernel⟩

private theorem seedRow113_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow113 = true := by
  decide +kernel

private def seedRow114 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨114, by decide +kernel⟩

private theorem seedRow114_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow114 = true := by
  decide +kernel

theorem secondNear_suffix_slice_020 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 110).take 5).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow110_checked
  · exact seedRow111_checked
  · exact seedRow112_checked
  · exact seedRow113_checked
  · exact seedRow114_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
