import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow194 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨194, by decide +kernel⟩

private theorem seedRow194_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow194).drop 0).take 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow194) = true := by
  decide +kernel

private theorem seedRow194_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow194).drop 2).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow194) = true := by
  decide +kernel

private theorem seedRow194_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow194).drop 5).take 10).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow194) = true := by
  decide +kernel

private theorem seedRow194_part3 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow194).drop 15).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow194) = true := by
  decide +kernel

private theorem seedRow194_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow194 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow194).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow194) = true
  refine all_of_verified_fourth_slice seedRow194_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow194).drop 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow194) = true
  refine all_of_verified_fourth_slice seedRow194_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow194).drop 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow194) = true
  refine all_of_verified_fourth_slice seedRow194_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow194).drop 15).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow194) = true
  refine all_of_verified_fourth_slice seedRow194_part3 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow194).drop 18).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow194) = true
  decide +kernel

private def seedRow195 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨195, by decide +kernel⟩

private theorem seedRow195_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow195).drop 0).take 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow195) = true := by
  decide +kernel

private theorem seedRow195_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow195).drop 2).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow195) = true := by
  decide +kernel

private theorem seedRow195_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow195).drop 6).take 11).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow195) = true := by
  decide +kernel

private theorem seedRow195_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow195 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow195).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow195) = true
  refine all_of_verified_fourth_slice seedRow195_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow195).drop 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow195) = true
  refine all_of_verified_fourth_slice seedRow195_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow195).drop 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow195) = true
  refine all_of_verified_fourth_slice seedRow195_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow195).drop 17).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow195) = true
  decide +kernel

theorem firstNear_suffix_slice_043 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 194).take 2).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow194_checked
  · exact seedRow195_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
