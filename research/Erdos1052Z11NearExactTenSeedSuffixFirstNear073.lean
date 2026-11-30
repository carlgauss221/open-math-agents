import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow354 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨354, by decide +kernel⟩

private theorem seedRow354_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow354).drop 0).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow354) = true := by
  decide +kernel

private theorem seedRow354_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow354).drop 6).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow354) = true := by
  decide +kernel

private theorem seedRow354_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow354).drop 9).take 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow354) = true := by
  decide +kernel

private theorem seedRow354_part3 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow354).drop 18).take 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow354) = true := by
  decide +kernel

private theorem seedRow354_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow354 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow354).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow354) = true
  refine all_of_verified_fourth_slice seedRow354_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow354).drop 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow354) = true
  refine all_of_verified_fourth_slice seedRow354_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow354).drop 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow354) = true
  refine all_of_verified_fourth_slice seedRow354_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow354).drop 18).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow354) = true
  refine all_of_verified_fourth_slice seedRow354_part3 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow354).drop 20).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow354) = true
  decide +kernel

private def seedRow355 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨355, by decide +kernel⟩

private theorem seedRow355_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow355).drop 0).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow355) = true := by
  decide +kernel

private theorem seedRow355_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow355).drop 5).take 8).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow355) = true := by
  decide +kernel

private theorem seedRow355_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow355).drop 13).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow355) = true := by
  decide +kernel

private theorem seedRow355_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow355 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow355).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow355) = true
  refine all_of_verified_fourth_slice seedRow355_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow355).drop 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow355) = true
  refine all_of_verified_fourth_slice seedRow355_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow355).drop 13).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow355) = true
  refine all_of_verified_fourth_slice seedRow355_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow355).drop 17).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow355) = true
  decide +kernel

private def seedRow356 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨356, by decide +kernel⟩

private theorem seedRow356_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow356).drop 0).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow356) = true := by
  decide +kernel

private theorem seedRow356_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow356).drop 4).take 8).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow356) = true := by
  decide +kernel

private theorem seedRow356_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow356).drop 12).take 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow356) = true := by
  decide +kernel

private theorem seedRow356_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow356 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow356).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow356) = true
  refine all_of_verified_fourth_slice seedRow356_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow356).drop 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow356) = true
  refine all_of_verified_fourth_slice seedRow356_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow356).drop 12).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow356) = true
  refine all_of_verified_fourth_slice seedRow356_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow356).drop 14).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow356) = true
  decide +kernel

theorem firstNear_suffix_slice_073 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 354).take 3).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow354_checked
  · exact seedRow355_checked
  · exact seedRow356_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
