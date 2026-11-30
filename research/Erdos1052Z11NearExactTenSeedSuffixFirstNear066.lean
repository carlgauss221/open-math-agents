import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow318 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨318, by decide +kernel⟩

private theorem seedRow318_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow318 = true := by
  decide +kernel

private def seedRow319 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨319, by decide +kernel⟩

private theorem seedRow319_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow319 = true := by
  decide +kernel

private def seedRow320 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨320, by decide +kernel⟩

private theorem seedRow320_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow320 = true := by
  decide +kernel

private def seedRow321 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨321, by decide +kernel⟩

private theorem seedRow321_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow321 = true := by
  decide +kernel

private def seedRow322 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨322, by decide +kernel⟩

private theorem seedRow322_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow322 = true := by
  decide +kernel

private def seedRow323 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨323, by decide +kernel⟩

private theorem seedRow323_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow323 = true := by
  decide +kernel

private def seedRow324 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨324, by decide +kernel⟩

private theorem seedRow324_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow324 = true := by
  decide +kernel

private def seedRow325 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨325, by decide +kernel⟩

private theorem seedRow325_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow325).drop 0).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow325) = true := by
  decide +kernel

private theorem seedRow325_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow325).drop 4).take 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow325) = true := by
  decide +kernel

private theorem seedRow325_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow325).drop 13).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow325) = true := by
  decide +kernel

private theorem seedRow325_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow325 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow325).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow325) = true
  refine all_of_verified_fourth_slice seedRow325_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow325).drop 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow325) = true
  refine all_of_verified_fourth_slice seedRow325_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow325).drop 13).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow325) = true
  refine all_of_verified_fourth_slice seedRow325_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow325).drop 18).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow325) = true
  decide +kernel

theorem firstNear_suffix_slice_066 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 318).take 8).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow318_checked
  · exact seedRow319_checked
  · exact seedRow320_checked
  · exact seedRow321_checked
  · exact seedRow322_checked
  · exact seedRow323_checked
  · exact seedRow324_checked
  · exact seedRow325_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
