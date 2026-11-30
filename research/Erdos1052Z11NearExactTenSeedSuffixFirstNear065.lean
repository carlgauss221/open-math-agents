import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow315 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨315, by decide +kernel⟩

private theorem seedRow315_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow315).drop 0).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow315) = true := by
  decide +kernel

private theorem seedRow315_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow315).drop 5).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow315) = true := by
  decide +kernel

private theorem seedRow315_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow315).drop 8).take 10).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow315) = true := by
  decide +kernel

private theorem seedRow315_part3 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow315).drop 18).take 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow315) = true := by
  decide +kernel

private theorem seedRow315_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow315 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow315).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow315) = true
  refine all_of_verified_fourth_slice seedRow315_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow315).drop 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow315) = true
  refine all_of_verified_fourth_slice seedRow315_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow315).drop 8).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow315) = true
  refine all_of_verified_fourth_slice seedRow315_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow315).drop 18).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow315) = true
  refine all_of_verified_fourth_slice seedRow315_part3 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow315).drop 20).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow315) = true
  decide +kernel

private def seedRow316 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨316, by decide +kernel⟩

private theorem seedRow316_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow316).drop 0).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow316) = true := by
  decide +kernel

private theorem seedRow316_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow316).drop 5).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow316) = true := by
  decide +kernel

private theorem seedRow316_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow316).drop 10).take 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow316) = true := by
  decide +kernel

private theorem seedRow316_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow316 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow316).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow316) = true
  refine all_of_verified_fourth_slice seedRow316_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow316).drop 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow316) = true
  refine all_of_verified_fourth_slice seedRow316_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow316).drop 10).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow316) = true
  refine all_of_verified_fourth_slice seedRow316_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow316).drop 17).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow316) = true
  decide +kernel

private def seedRow317 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨317, by decide +kernel⟩

private theorem seedRow317_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow317).drop 0).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow317) = true := by
  decide +kernel

private theorem seedRow317_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow317).drop 4).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow317) = true := by
  decide +kernel

private theorem seedRow317_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow317).drop 10).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow317) = true := by
  decide +kernel

private theorem seedRow317_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow317 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow317).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow317) = true
  refine all_of_verified_fourth_slice seedRow317_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow317).drop 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow317) = true
  refine all_of_verified_fourth_slice seedRow317_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow317).drop 10).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow317) = true
  refine all_of_verified_fourth_slice seedRow317_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow317).drop 15).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow317) = true
  decide +kernel

theorem firstNear_suffix_slice_065 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 315).take 3).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow315_checked
  · exact seedRow316_checked
  · exact seedRow317_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
