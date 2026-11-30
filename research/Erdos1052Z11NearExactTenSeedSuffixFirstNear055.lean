import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow280 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨280, by decide +kernel⟩

private theorem seedRow280_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow280).drop 0).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow280) = true := by
  decide +kernel

private theorem seedRow280_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow280).drop 4).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow280) = true := by
  decide +kernel

private theorem seedRow280_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow280).drop 8).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow280) = true := by
  decide +kernel

private theorem seedRow280_part3 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow280).drop 12).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow280) = true := by
  decide +kernel

private theorem seedRow280_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow280 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow280).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow280) = true
  refine all_of_verified_fourth_slice seedRow280_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow280).drop 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow280) = true
  refine all_of_verified_fourth_slice seedRow280_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow280).drop 8).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow280) = true
  refine all_of_verified_fourth_slice seedRow280_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow280).drop 12).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow280) = true
  refine all_of_verified_fourth_slice seedRow280_part3 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow280).drop 15).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow280) = true
  decide +kernel

theorem firstNear_suffix_slice_055 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 280).take 1).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow280_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
