import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow283 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨283, by decide +kernel⟩

private theorem seedRow283_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow283).drop 0).take 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow283) = true := by
  decide +kernel

private theorem seedRow283_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow283).drop 2).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow283) = true := by
  decide +kernel

private theorem seedRow283_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow283).drop 6).take 11).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow283) = true := by
  decide +kernel

private theorem seedRow283_part3 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow283).drop 17).take 1).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow283) = true := by
  decide +kernel

private theorem seedRow283_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow283 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow283).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow283) = true
  refine all_of_verified_fourth_slice seedRow283_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow283).drop 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow283) = true
  refine all_of_verified_fourth_slice seedRow283_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow283).drop 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow283) = true
  refine all_of_verified_fourth_slice seedRow283_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow283).drop 17).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow283) = true
  refine all_of_verified_fourth_slice seedRow283_part3 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow283).drop 18).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow283) = true
  decide +kernel

private def seedRow284 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨284, by decide +kernel⟩

private theorem seedRow284_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow284).drop 0).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow284) = true := by
  decide +kernel

private theorem seedRow284_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow284).drop 4).take 8).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow284) = true := by
  decide +kernel

private theorem seedRow284_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow284).drop 12).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow284) = true := by
  decide +kernel

private theorem seedRow284_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow284 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow284).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow284) = true
  refine all_of_verified_fourth_slice seedRow284_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow284).drop 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow284) = true
  refine all_of_verified_fourth_slice seedRow284_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow284).drop 12).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow284) = true
  refine all_of_verified_fourth_slice seedRow284_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow284).drop 16).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow284) = true
  decide +kernel

private def seedRow285 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨285, by decide +kernel⟩

private theorem seedRow285_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow285 = true := by
  decide +kernel

theorem firstNear_suffix_slice_057 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 283).take 3).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow283_checked
  · exact seedRow284_checked
  · exact seedRow285_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
