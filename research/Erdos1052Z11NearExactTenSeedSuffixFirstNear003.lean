import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow9 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨9, by decide +kernel⟩

private theorem seedRow9_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow9).drop 0).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow9) = true := by
  decide +kernel

private theorem seedRow9_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow9).drop 3).take 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow9) = true := by
  decide +kernel

private theorem seedRow9_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow9).drop 5).take 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow9) = true := by
  decide +kernel

private theorem seedRow9_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow9 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow9).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow9) = true
  refine all_of_verified_fourth_slice seedRow9_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow9).drop 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow9) = true
  refine all_of_verified_fourth_slice seedRow9_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow9).drop 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow9) = true
  refine all_of_verified_fourth_slice seedRow9_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow9).drop 14).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow9) = true
  decide +kernel

private def seedRow10 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨10, by decide +kernel⟩

private theorem seedRow10_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow10).drop 0).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow10) = true := by
  decide +kernel

private theorem seedRow10_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow10).drop 3).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow10) = true := by
  decide +kernel

private theorem seedRow10_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow10).drop 7).take 8).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow10) = true := by
  decide +kernel

private theorem seedRow10_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow10 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow10).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow10) = true
  refine all_of_verified_fourth_slice seedRow10_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow10).drop 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow10) = true
  refine all_of_verified_fourth_slice seedRow10_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow10).drop 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow10) = true
  refine all_of_verified_fourth_slice seedRow10_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow10).drop 15).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow10) = true
  decide +kernel

theorem firstNear_suffix_slice_003 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 9).take 2).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow9_checked
  · exact seedRow10_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
