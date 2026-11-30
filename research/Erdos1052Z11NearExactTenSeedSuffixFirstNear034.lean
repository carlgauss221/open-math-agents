import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow153 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨153, by decide +kernel⟩

private theorem seedRow153_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow153 = true := by
  decide +kernel

private def seedRow154 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨154, by decide +kernel⟩

private theorem seedRow154_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow154).drop 0).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow154) = true := by
  decide +kernel

private theorem seedRow154_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow154).drop 3).take 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow154) = true := by
  decide +kernel

private theorem seedRow154_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow154).drop 10).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow154) = true := by
  decide +kernel

private theorem seedRow154_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow154 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow154).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow154) = true
  refine all_of_verified_fourth_slice seedRow154_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow154).drop 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow154) = true
  refine all_of_verified_fourth_slice seedRow154_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow154).drop 10).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow154) = true
  refine all_of_verified_fourth_slice seedRow154_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow154).drop 13).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow154) = true
  decide +kernel

private def seedRow155 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨155, by decide +kernel⟩

private theorem seedRow155_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow155).drop 0).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow155) = true := by
  decide +kernel

private theorem seedRow155_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow155).drop 3).take 8).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow155) = true := by
  decide +kernel

private theorem seedRow155_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow155 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow155).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow155) = true
  refine all_of_verified_fourth_slice seedRow155_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow155).drop 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow155) = true
  refine all_of_verified_fourth_slice seedRow155_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow155).drop 11).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow155) = true
  decide +kernel

theorem firstNear_suffix_slice_034 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 153).take 3).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow153_checked
  · exact seedRow154_checked
  · exact seedRow155_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
