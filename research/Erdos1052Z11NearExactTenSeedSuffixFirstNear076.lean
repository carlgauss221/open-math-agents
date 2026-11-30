import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow367 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨367, by decide +kernel⟩

private theorem seedRow367_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow367 = true := by
  decide +kernel

private def seedRow368 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨368, by decide +kernel⟩

private theorem seedRow368_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow368 = true := by
  decide +kernel

private def seedRow369 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨369, by decide +kernel⟩

private theorem seedRow369_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow369 = true := by
  decide +kernel

private def seedRow370 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨370, by decide +kernel⟩

private theorem seedRow370_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow370 = true := by
  decide +kernel

private def seedRow371 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨371, by decide +kernel⟩

private theorem seedRow371_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow371 = true := by
  decide +kernel

private def seedRow372 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨372, by decide +kernel⟩

private theorem seedRow372_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow372).drop 0).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow372) = true := by
  decide +kernel

private theorem seedRow372_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow372).drop 6).take 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow372) = true := by
  decide +kernel

private theorem seedRow372_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow372).drop 15).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow372) = true := by
  decide +kernel

private theorem seedRow372_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow372 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow372).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow372) = true
  refine all_of_verified_fourth_slice seedRow372_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow372).drop 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow372) = true
  refine all_of_verified_fourth_slice seedRow372_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow372).drop 15).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow372) = true
  refine all_of_verified_fourth_slice seedRow372_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow372).drop 18).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow372) = true
  decide +kernel

private def seedRow373 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨373, by decide +kernel⟩

private theorem seedRow373_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow373 = true := by
  decide +kernel

theorem firstNear_suffix_slice_076 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 367).take 7).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow367_checked
  · exact seedRow368_checked
  · exact seedRow369_checked
  · exact seedRow370_checked
  · exact seedRow371_checked
  · exact seedRow372_checked
  · exact seedRow373_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
