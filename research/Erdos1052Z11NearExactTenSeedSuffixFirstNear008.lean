import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow41 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨41, by decide +kernel⟩

private theorem seedRow41_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow41).drop 0).take 1).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow41) = true := by
  decide +kernel

private theorem seedRow41_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow41).drop 1).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow41) = true := by
  decide +kernel

private theorem seedRow41_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow41).drop 4).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow41) = true := by
  decide +kernel

private theorem seedRow41_part3 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow41).drop 7).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow41) = true := by
  decide +kernel

private theorem seedRow41_part4 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow41).drop 11).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow41) = true := by
  decide +kernel

private theorem seedRow41_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow41 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow41).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow41) = true
  refine all_of_verified_fourth_slice seedRow41_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow41).drop 1).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow41) = true
  refine all_of_verified_fourth_slice seedRow41_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow41).drop 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow41) = true
  refine all_of_verified_fourth_slice seedRow41_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow41).drop 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow41) = true
  refine all_of_verified_fourth_slice seedRow41_part3 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow41).drop 11).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow41) = true
  refine all_of_verified_fourth_slice seedRow41_part4 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow41).drop 17).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow41) = true
  decide +kernel

private def seedRow42 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨42, by decide +kernel⟩

private theorem seedRow42_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow42).drop 0).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow42) = true := by
  decide +kernel

private theorem seedRow42_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow42).drop 6).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow42) = true := by
  decide +kernel

private theorem seedRow42_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow42 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow42).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow42) = true
  refine all_of_verified_fourth_slice seedRow42_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow42).drop 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow42) = true
  refine all_of_verified_fourth_slice seedRow42_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow42).drop 12).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow42) = true
  decide +kernel

theorem firstNear_suffix_slice_008 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 41).take 2).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow41_checked
  · exact seedRow42_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
