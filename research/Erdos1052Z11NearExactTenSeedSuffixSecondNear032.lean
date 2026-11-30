import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow211 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨211, by decide +kernel⟩

private theorem seedRow211_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow211 = true := by
  decide +kernel

private def seedRow212 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨212, by decide +kernel⟩

private theorem seedRow212_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow212 = true := by
  decide +kernel

private def seedRow213 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨213, by decide +kernel⟩

private theorem seedRow213_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow213 = true := by
  decide +kernel

private def seedRow214 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨214, by decide +kernel⟩

private theorem seedRow214_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow214 = true := by
  decide +kernel

private def seedRow215 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨215, by decide +kernel⟩

private theorem seedRow215_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow215 = true := by
  decide +kernel

private def seedRow216 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨216, by decide +kernel⟩

private theorem seedRow216_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow216 = true := by
  decide +kernel

private def seedRow217 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨217, by decide +kernel⟩

private theorem seedRow217_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow217 = true := by
  decide +kernel

private def seedRow218 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨218, by decide +kernel⟩

private theorem seedRow218_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow218).drop 0).take 3).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow218) = true := by
  decide +kernel

private theorem seedRow218_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow218).drop 3).take 11).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow218) = true := by
  decide +kernel

private theorem seedRow218_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow218).drop 14).take 1).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow218) = true := by
  decide +kernel

private theorem seedRow218_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow218 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow218).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow218) = true
  refine all_of_verified_fourth_slice seedRow218_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow218).drop 3).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow218) = true
  refine all_of_verified_fourth_slice seedRow218_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow218).drop 14).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow218) = true
  refine all_of_verified_fourth_slice seedRow218_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow218).drop 15).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow218) = true
  decide +kernel

private def seedRow219 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨219, by decide +kernel⟩

private theorem seedRow219_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow219 = true := by
  decide +kernel

private def seedRow220 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨220, by decide +kernel⟩

private theorem seedRow220_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow220 = true := by
  decide +kernel

theorem secondNear_suffix_slice_032 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 211).take 10).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow211_checked
  · exact seedRow212_checked
  · exact seedRow213_checked
  · exact seedRow214_checked
  · exact seedRow215_checked
  · exact seedRow216_checked
  · exact seedRow217_checked
  · exact seedRow218_checked
  · exact seedRow219_checked
  · exact seedRow220_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
