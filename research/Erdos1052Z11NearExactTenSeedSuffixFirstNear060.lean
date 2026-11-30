import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow295 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨295, by decide +kernel⟩

private theorem seedRow295_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow295 = true := by
  decide +kernel

private def seedRow296 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨296, by decide +kernel⟩

private theorem seedRow296_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow296).drop 0).take 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow296) = true := by
  decide +kernel

private theorem seedRow296_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow296).drop 2).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow296) = true := by
  decide +kernel

private theorem seedRow296_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow296).drop 6).take 10).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow296) = true := by
  decide +kernel

private theorem seedRow296_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow296 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow296).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow296) = true
  refine all_of_verified_fourth_slice seedRow296_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow296).drop 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow296) = true
  refine all_of_verified_fourth_slice seedRow296_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow296).drop 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow296) = true
  refine all_of_verified_fourth_slice seedRow296_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow296).drop 16).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow296) = true
  decide +kernel

private def seedRow297 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨297, by decide +kernel⟩

private theorem seedRow297_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow297).drop 0).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow297) = true := by
  decide +kernel

private theorem seedRow297_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow297).drop 3).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow297) = true := by
  decide +kernel

private theorem seedRow297_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow297).drop 7).take 10).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow297) = true := by
  decide +kernel

private theorem seedRow297_part3 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow297).drop 17).take 1).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow297) = true := by
  decide +kernel

private theorem seedRow297_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow297 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow297).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow297) = true
  refine all_of_verified_fourth_slice seedRow297_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow297).drop 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow297) = true
  refine all_of_verified_fourth_slice seedRow297_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow297).drop 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow297) = true
  refine all_of_verified_fourth_slice seedRow297_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow297).drop 17).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow297) = true
  refine all_of_verified_fourth_slice seedRow297_part3 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow297).drop 18).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow297) = true
  decide +kernel

theorem firstNear_suffix_slice_060 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 295).take 3).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow295_checked
  · exact seedRow296_checked
  · exact seedRow297_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
