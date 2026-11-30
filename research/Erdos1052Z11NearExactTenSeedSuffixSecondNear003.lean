import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow16 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨16, by decide +kernel⟩

private theorem seedRow16_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow16 = true := by
  decide +kernel

private def seedRow17 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨17, by decide +kernel⟩

private theorem seedRow17_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow17 = true := by
  decide +kernel

private def seedRow18 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨18, by decide +kernel⟩

private theorem seedRow18_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow18).drop 0).take 5).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow18) = true := by
  decide +kernel

private theorem seedRow18_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow18).drop 5).take 8).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow18) = true := by
  decide +kernel

private theorem seedRow18_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow18).drop 13).take 1).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow18) = true := by
  decide +kernel

private theorem seedRow18_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow18 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow18).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow18) = true
  refine all_of_verified_fourth_slice seedRow18_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow18).drop 5).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow18) = true
  refine all_of_verified_fourth_slice seedRow18_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow18).drop 13).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow18) = true
  refine all_of_verified_fourth_slice seedRow18_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow18).drop 14).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow18) = true
  decide +kernel

private def seedRow19 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨19, by decide +kernel⟩

private theorem seedRow19_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow19).drop 0).take 4).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow19) = true := by
  decide +kernel

private theorem seedRow19_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow19).drop 4).take 8).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow19) = true := by
  decide +kernel

private theorem seedRow19_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow19 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow19).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow19) = true
  refine all_of_verified_fourth_slice seedRow19_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow19).drop 4).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow19) = true
  refine all_of_verified_fourth_slice seedRow19_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow19).drop 12).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow19) = true
  decide +kernel

private def seedRow20 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨20, by decide +kernel⟩

private theorem seedRow20_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow20).drop 0).take 5).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow20) = true := by
  decide +kernel

private theorem seedRow20_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow20).drop 5).take 9).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow20) = true := by
  decide +kernel

private theorem seedRow20_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow20 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow20).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow20) = true
  refine all_of_verified_fourth_slice seedRow20_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow20).drop 5).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow20) = true
  refine all_of_verified_fourth_slice seedRow20_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow20).drop 14).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow20) = true
  decide +kernel

theorem secondNear_suffix_slice_003 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 16).take 5).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow16_checked
  · exact seedRow17_checked
  · exact seedRow18_checked
  · exact seedRow19_checked
  · exact seedRow20_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
