import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow503 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨503, by decide +kernel⟩

private theorem seedRow503_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow503).drop 0).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow503) = true := by
  decide +kernel

private theorem seedRow503_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow503).drop 4).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow503) = true := by
  decide +kernel

private theorem seedRow503_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow503).drop 9).take 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow503) = true := by
  decide +kernel

private theorem seedRow503_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow503 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow503).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow503) = true
  refine all_of_verified_fourth_slice seedRow503_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow503).drop 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow503) = true
  refine all_of_verified_fourth_slice seedRow503_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow503).drop 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow503) = true
  refine all_of_verified_fourth_slice seedRow503_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow503).drop 16).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow503) = true
  decide +kernel

private def seedRow504 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨504, by decide +kernel⟩

private theorem seedRow504_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow504).drop 0).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow504) = true := by
  decide +kernel

private theorem seedRow504_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow504).drop 4).take 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow504) = true := by
  decide +kernel

private theorem seedRow504_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow504).drop 13).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow504) = true := by
  decide +kernel

private theorem seedRow504_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow504 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow504).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow504) = true
  refine all_of_verified_fourth_slice seedRow504_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow504).drop 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow504) = true
  refine all_of_verified_fourth_slice seedRow504_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow504).drop 13).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow504) = true
  refine all_of_verified_fourth_slice seedRow504_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow504).drop 16).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow504) = true
  decide +kernel

private def seedRow505 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨505, by decide +kernel⟩

private theorem seedRow505_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow505 = true := by
  decide +kernel

theorem firstNear_suffix_slice_093 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 503).take 3).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow503_checked
  · exact seedRow504_checked
  · exact seedRow505_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
