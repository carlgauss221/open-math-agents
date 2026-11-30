import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow281 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨281, by decide +kernel⟩

private theorem seedRow281_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow281).drop 0).take 1).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow281) = true := by
  decide +kernel

private theorem seedRow281_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow281).drop 1).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow281) = true := by
  decide +kernel

private theorem seedRow281_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow281).drop 6).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow281) = true := by
  decide +kernel

private theorem seedRow281_part3 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow281).drop 11).take 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow281) = true := by
  decide +kernel

private theorem seedRow281_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow281 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow281).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow281) = true
  refine all_of_verified_fourth_slice seedRow281_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow281).drop 1).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow281) = true
  refine all_of_verified_fourth_slice seedRow281_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow281).drop 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow281) = true
  refine all_of_verified_fourth_slice seedRow281_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow281).drop 11).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow281) = true
  refine all_of_verified_fourth_slice seedRow281_part3 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow281).drop 18).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow281) = true
  decide +kernel

private def seedRow282 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨282, by decide +kernel⟩

private theorem seedRow282_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow282 = true := by
  decide +kernel

theorem firstNear_suffix_slice_056 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 281).take 2).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow281_checked
  · exact seedRow282_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
