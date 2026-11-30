import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow149 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨149, by decide +kernel⟩

private theorem seedRow149_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow149).drop 0).take 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow149) = true := by
  decide +kernel

private theorem seedRow149_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow149).drop 2).take 1).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow149) = true := by
  decide +kernel

private theorem seedRow149_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow149).drop 3).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow149) = true := by
  decide +kernel

private theorem seedRow149_part3 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow149).drop 7).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow149) = true := by
  decide +kernel

private theorem seedRow149_part4 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow149).drop 11).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow149) = true := by
  decide +kernel

private theorem seedRow149_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow149 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow149).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow149) = true
  refine all_of_verified_fourth_slice seedRow149_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow149).drop 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow149) = true
  refine all_of_verified_fourth_slice seedRow149_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow149).drop 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow149) = true
  refine all_of_verified_fourth_slice seedRow149_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow149).drop 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow149) = true
  refine all_of_verified_fourth_slice seedRow149_part3 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow149).drop 11).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow149) = true
  refine all_of_verified_fourth_slice seedRow149_part4 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow149).drop 15).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow149) = true
  decide +kernel

theorem firstNear_suffix_slice_031 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 149).take 1).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow149_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
