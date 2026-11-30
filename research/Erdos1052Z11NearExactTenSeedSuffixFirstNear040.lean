import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow180 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨180, by decide +kernel⟩

private theorem seedRow180_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow180 = true := by
  decide +kernel

private def seedRow181 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨181, by decide +kernel⟩

private theorem seedRow181_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow181).drop 0).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow181) = true := by
  decide +kernel

private theorem seedRow181_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow181).drop 3).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow181) = true := by
  decide +kernel

private theorem seedRow181_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow181).drop 8).take 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow181) = true := by
  decide +kernel

private theorem seedRow181_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow181 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow181).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow181) = true
  refine all_of_verified_fourth_slice seedRow181_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow181).drop 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow181) = true
  refine all_of_verified_fourth_slice seedRow181_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow181).drop 8).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow181) = true
  refine all_of_verified_fourth_slice seedRow181_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow181).drop 17).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow181) = true
  decide +kernel

private def seedRow182 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨182, by decide +kernel⟩

private theorem seedRow182_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow182).drop 0).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow182) = true := by
  decide +kernel

private theorem seedRow182_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow182).drop 3).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow182) = true := by
  decide +kernel

private theorem seedRow182_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow182).drop 9).take 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow182) = true := by
  decide +kernel

private theorem seedRow182_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow182 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow182).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow182) = true
  refine all_of_verified_fourth_slice seedRow182_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow182).drop 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow182) = true
  refine all_of_verified_fourth_slice seedRow182_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow182).drop 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow182) = true
  refine all_of_verified_fourth_slice seedRow182_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow182).drop 16).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow182) = true
  decide +kernel

theorem firstNear_suffix_slice_040 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 180).take 3).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow180_checked
  · exact seedRow181_checked
  · exact seedRow182_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
