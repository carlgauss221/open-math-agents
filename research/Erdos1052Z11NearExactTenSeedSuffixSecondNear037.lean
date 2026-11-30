import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow246 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨246, by decide +kernel⟩

private theorem seedRow246_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow246).drop 0).take 2).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow246) = true := by
  decide +kernel

private theorem seedRow246_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow246).drop 2).take 4).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow246) = true := by
  decide +kernel

private theorem seedRow246_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow246).drop 6).take 12).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow246) = true := by
  decide +kernel

private theorem seedRow246_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow246 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow246).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow246) = true
  refine all_of_verified_fourth_slice seedRow246_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow246).drop 2).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow246) = true
  refine all_of_verified_fourth_slice seedRow246_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow246).drop 6).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow246) = true
  refine all_of_verified_fourth_slice seedRow246_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow246).drop 18).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow246) = true
  decide +kernel

private def seedRow247 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨247, by decide +kernel⟩

private theorem seedRow247_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow247 = true := by
  decide +kernel

private def seedRow248 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨248, by decide +kernel⟩

private theorem seedRow248_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow248).drop 0).take 4).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow248) = true := by
  decide +kernel

private theorem seedRow248_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow248).drop 4).take 7).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow248) = true := by
  decide +kernel

private theorem seedRow248_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow248).drop 11).take 7).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow248) = true := by
  decide +kernel

private theorem seedRow248_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow248 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow248).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow248) = true
  refine all_of_verified_fourth_slice seedRow248_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow248).drop 4).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow248) = true
  refine all_of_verified_fourth_slice seedRow248_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow248).drop 11).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow248) = true
  refine all_of_verified_fourth_slice seedRow248_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow248).drop 18).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow248) = true
  decide +kernel

theorem secondNear_suffix_slice_037 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 246).take 3).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow246_checked
  · exact seedRow247_checked
  · exact seedRow248_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
