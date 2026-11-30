import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow221 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨221, by decide +kernel⟩

private theorem seedRow221_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow221 = true := by
  decide +kernel

private def seedRow222 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨222, by decide +kernel⟩

private theorem seedRow222_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow222).drop 0).take 5).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow222) = true := by
  decide +kernel

private theorem seedRow222_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow222).drop 5).take 7).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow222) = true := by
  decide +kernel

private theorem seedRow222_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow222).drop 12).take 4).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow222) = true := by
  decide +kernel

private theorem seedRow222_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow222 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow222).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow222) = true
  refine all_of_verified_fourth_slice seedRow222_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow222).drop 5).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow222) = true
  refine all_of_verified_fourth_slice seedRow222_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow222).drop 12).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow222) = true
  refine all_of_verified_fourth_slice seedRow222_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow222).drop 16).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow222) = true
  decide +kernel

private def seedRow223 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨223, by decide +kernel⟩

private theorem seedRow223_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow223 = true := by
  decide +kernel

private def seedRow224 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨224, by decide +kernel⟩

private theorem seedRow224_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow224 = true := by
  decide +kernel

private def seedRow225 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨225, by decide +kernel⟩

private theorem seedRow225_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow225 = true := by
  decide +kernel

private def seedRow226 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨226, by decide +kernel⟩

private theorem seedRow226_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow226 = true := by
  decide +kernel

private def seedRow227 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨227, by decide +kernel⟩

private theorem seedRow227_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow227 = true := by
  decide +kernel

private def seedRow228 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨228, by decide +kernel⟩

private theorem seedRow228_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow228 = true := by
  decide +kernel

private def seedRow229 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨229, by decide +kernel⟩

private theorem seedRow229_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow229 = true := by
  decide +kernel

theorem secondNear_suffix_slice_033 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 221).take 9).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow221_checked
  · exact seedRow222_checked
  · exact seedRow223_checked
  · exact seedRow224_checked
  · exact seedRow225_checked
  · exact seedRow226_checked
  · exact seedRow227_checked
  · exact seedRow228_checked
  · exact seedRow229_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
