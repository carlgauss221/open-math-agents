import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow60 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨60, by decide +kernel⟩

private theorem seedRow60_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow60).drop 0).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow60) = true := by
  decide +kernel

private theorem seedRow60_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow60).drop 4).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow60) = true := by
  decide +kernel

private theorem seedRow60_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow60).drop 9).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow60) = true := by
  decide +kernel

private theorem seedRow60_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow60 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow60).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow60) = true
  refine all_of_verified_fourth_slice seedRow60_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow60).drop 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow60) = true
  refine all_of_verified_fourth_slice seedRow60_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow60).drop 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow60) = true
  refine all_of_verified_fourth_slice seedRow60_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow60).drop 14).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow60) = true
  decide +kernel

private def seedRow61 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨61, by decide +kernel⟩

private theorem seedRow61_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow61).drop 0).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow61) = true := by
  decide +kernel

private theorem seedRow61_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow61).drop 3).take 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow61) = true := by
  decide +kernel

private theorem seedRow61_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow61).drop 5).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow61) = true := by
  decide +kernel

private theorem seedRow61_part3 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow61).drop 11).take 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow61) = true := by
  decide +kernel

private theorem seedRow61_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow61 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow61).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow61) = true
  refine all_of_verified_fourth_slice seedRow61_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow61).drop 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow61) = true
  refine all_of_verified_fourth_slice seedRow61_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow61).drop 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow61) = true
  refine all_of_verified_fourth_slice seedRow61_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow61).drop 11).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow61) = true
  refine all_of_verified_fourth_slice seedRow61_part3 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow61).drop 13).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow61) = true
  decide +kernel

theorem firstNear_suffix_slice_012 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 60).take 2).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow60_checked
  · exact seedRow61_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
