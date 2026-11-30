import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow294 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨294, by decide +kernel⟩

private theorem seedRow294_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow294).drop 0).take 1).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow294) = true := by
  decide +kernel

private theorem seedRow294_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow294).drop 1).take 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow294) = true := by
  decide +kernel

private theorem seedRow294_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow294).drop 3).take 1).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow294) = true := by
  decide +kernel

private theorem seedRow294_part3 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow294).drop 4).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow294) = true := by
  decide +kernel

private theorem seedRow294_part4 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow294).drop 9).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow294) = true := by
  decide +kernel

private theorem seedRow294_part5 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow294).drop 13).take 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow294) = true := by
  decide +kernel

private theorem seedRow294_part6 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow294).drop 15).take 1).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow294) = true := by
  decide +kernel

private theorem seedRow294_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow294 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow294).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow294) = true
  refine all_of_verified_fourth_slice seedRow294_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow294).drop 1).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow294) = true
  refine all_of_verified_fourth_slice seedRow294_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow294).drop 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow294) = true
  refine all_of_verified_fourth_slice seedRow294_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow294).drop 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow294) = true
  refine all_of_verified_fourth_slice seedRow294_part3 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow294).drop 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow294) = true
  refine all_of_verified_fourth_slice seedRow294_part4 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow294).drop 13).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow294) = true
  refine all_of_verified_fourth_slice seedRow294_part5 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow294).drop 15).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow294) = true
  refine all_of_verified_fourth_slice seedRow294_part6 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow294).drop 16).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow294) = true
  decide +kernel

theorem firstNear_suffix_slice_059 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 294).take 1).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow294_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
