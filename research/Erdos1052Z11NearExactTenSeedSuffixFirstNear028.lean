import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow137 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨137, by decide +kernel⟩

private theorem seedRow137_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow137).drop 0).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow137) = true := by
  decide +kernel

private theorem seedRow137_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow137).drop 5).take 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow137) = true := by
  decide +kernel

private theorem seedRow137_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow137).drop 7).take 8).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow137) = true := by
  decide +kernel

private theorem seedRow137_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow137 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow137).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow137) = true
  refine all_of_verified_fourth_slice seedRow137_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow137).drop 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow137) = true
  refine all_of_verified_fourth_slice seedRow137_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow137).drop 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow137) = true
  refine all_of_verified_fourth_slice seedRow137_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow137).drop 15).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow137) = true
  decide +kernel

private def seedRow138 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨138, by decide +kernel⟩

private theorem seedRow138_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow138).drop 0).take 1).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow138) = true := by
  decide +kernel

private theorem seedRow138_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow138).drop 1).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow138) = true := by
  decide +kernel

private theorem seedRow138_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow138).drop 4).take 8).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow138) = true := by
  decide +kernel

private theorem seedRow138_part3 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow138).drop 12).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow138) = true := by
  decide +kernel

private theorem seedRow138_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow138 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow138).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow138) = true
  refine all_of_verified_fourth_slice seedRow138_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow138).drop 1).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow138) = true
  refine all_of_verified_fourth_slice seedRow138_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow138).drop 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow138) = true
  refine all_of_verified_fourth_slice seedRow138_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow138).drop 12).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow138) = true
  refine all_of_verified_fourth_slice seedRow138_part3 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow138).drop 16).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow138) = true
  decide +kernel

theorem firstNear_suffix_slice_028 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 137).take 2).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow137_checked
  · exact seedRow138_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
