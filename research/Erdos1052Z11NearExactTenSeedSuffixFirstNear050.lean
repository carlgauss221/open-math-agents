import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow233 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨233, by decide +kernel⟩

private theorem seedRow233_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow233).drop 0).take 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow233) = true := by
  decide +kernel

private theorem seedRow233_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow233).drop 2).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow233) = true := by
  decide +kernel

private theorem seedRow233_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow233).drop 7).take 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow233) = true := by
  decide +kernel

private theorem seedRow233_part3 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow233).drop 16).take 1).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow233) = true := by
  decide +kernel

private theorem seedRow233_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow233 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow233).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow233) = true
  refine all_of_verified_fourth_slice seedRow233_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow233).drop 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow233) = true
  refine all_of_verified_fourth_slice seedRow233_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow233).drop 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow233) = true
  refine all_of_verified_fourth_slice seedRow233_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow233).drop 16).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow233) = true
  refine all_of_verified_fourth_slice seedRow233_part3 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow233).drop 17).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow233) = true
  decide +kernel

private def seedRow234 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨234, by decide +kernel⟩

private theorem seedRow234_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow234).drop 0).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow234) = true := by
  decide +kernel

private theorem seedRow234_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow234).drop 4).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow234) = true := by
  decide +kernel

private theorem seedRow234_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow234).drop 8).take 10).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow234) = true := by
  decide +kernel

private theorem seedRow234_part3 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow234).drop 18).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow234) = true := by
  decide +kernel

private theorem seedRow234_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow234 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow234).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow234) = true
  refine all_of_verified_fourth_slice seedRow234_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow234).drop 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow234) = true
  refine all_of_verified_fourth_slice seedRow234_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow234).drop 8).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow234) = true
  refine all_of_verified_fourth_slice seedRow234_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow234).drop 18).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow234) = true
  refine all_of_verified_fourth_slice seedRow234_part3 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow234).drop 21).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow234) = true
  decide +kernel

theorem firstNear_suffix_slice_050 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 233).take 2).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow233_checked
  · exact seedRow234_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
