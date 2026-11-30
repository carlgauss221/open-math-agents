import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow262 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨262, by decide +kernel⟩

private theorem seedRow262_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow262).drop 0).take 6).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow262) = true := by
  decide +kernel

private theorem seedRow262_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow262).drop 6).take 7).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow262) = true := by
  decide +kernel

private theorem seedRow262_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow262).drop 13).take 3).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow262) = true := by
  decide +kernel

private theorem seedRow262_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow262 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow262).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow262) = true
  refine all_of_verified_fourth_slice seedRow262_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow262).drop 6).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow262) = true
  refine all_of_verified_fourth_slice seedRow262_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow262).drop 13).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow262) = true
  refine all_of_verified_fourth_slice seedRow262_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow262).drop 16).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow262) = true
  decide +kernel

private def seedRow263 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨263, by decide +kernel⟩

private theorem seedRow263_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow263 = true := by
  decide +kernel

private def seedRow264 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨264, by decide +kernel⟩

private theorem seedRow264_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow264 = true := by
  decide +kernel

private def seedRow265 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨265, by decide +kernel⟩

private theorem seedRow265_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow265 = true := by
  decide +kernel

private def seedRow266 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨266, by decide +kernel⟩

private theorem seedRow266_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow266 = true := by
  decide +kernel

private def seedRow267 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨267, by decide +kernel⟩

private theorem seedRow267_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow267 = true := by
  decide +kernel

private def seedRow268 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨268, by decide +kernel⟩

private theorem seedRow268_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow268 = true := by
  decide +kernel

private def seedRow269 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨269, by decide +kernel⟩

private theorem seedRow269_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow269 = true := by
  decide +kernel

private def seedRow270 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨270, by decide +kernel⟩

private theorem seedRow270_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow270 = true := by
  decide +kernel

theorem secondNear_suffix_slice_040 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 262).take 9).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow262_checked
  · exact seedRow263_checked
  · exact seedRow264_checked
  · exact seedRow265_checked
  · exact seedRow266_checked
  · exact seedRow267_checked
  · exact seedRow268_checked
  · exact seedRow269_checked
  · exact seedRow270_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
