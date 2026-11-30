import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow128 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨128, by decide +kernel⟩

private theorem seedRow128_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow128).drop 0).take 1).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow128) = true := by
  decide +kernel

private theorem seedRow128_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow128).drop 1).take 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow128) = true := by
  decide +kernel

private theorem seedRow128_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow128).drop 3).take 1).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow128) = true := by
  decide +kernel

private theorem seedRow128_part3 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow128).drop 4).take 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow128) = true := by
  decide +kernel

private theorem seedRow128_part4 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow128).drop 6).take 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow128) = true := by
  decide +kernel

private theorem seedRow128_part5 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow128).drop 15).take 1).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow128) = true := by
  decide +kernel

private theorem seedRow128_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow128 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow128).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow128) = true
  refine all_of_verified_fourth_slice seedRow128_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow128).drop 1).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow128) = true
  refine all_of_verified_fourth_slice seedRow128_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow128).drop 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow128) = true
  refine all_of_verified_fourth_slice seedRow128_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow128).drop 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow128) = true
  refine all_of_verified_fourth_slice seedRow128_part3 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow128).drop 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow128) = true
  refine all_of_verified_fourth_slice seedRow128_part4 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow128).drop 15).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow128) = true
  refine all_of_verified_fourth_slice seedRow128_part5 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow128).drop 16).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow128) = true
  decide +kernel

theorem firstNear_suffix_slice_025 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 128).take 1).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow128_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
