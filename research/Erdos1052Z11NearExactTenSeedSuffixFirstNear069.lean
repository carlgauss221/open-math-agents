import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow332 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨332, by decide +kernel⟩

private theorem seedRow332_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow332).drop 0).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow332) = true := by
  decide +kernel

private theorem seedRow332_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow332).drop 4).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow332) = true := by
  decide +kernel

private theorem seedRow332_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow332).drop 10).take 8).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow332) = true := by
  decide +kernel

private theorem seedRow332_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow332 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow332).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow332) = true
  refine all_of_verified_fourth_slice seedRow332_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow332).drop 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow332) = true
  refine all_of_verified_fourth_slice seedRow332_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow332).drop 10).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow332) = true
  refine all_of_verified_fourth_slice seedRow332_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow332).drop 18).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow332) = true
  decide +kernel

private def seedRow333 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨333, by decide +kernel⟩

private theorem seedRow333_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow333 = true := by
  decide +kernel

private def seedRow334 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨334, by decide +kernel⟩

private theorem seedRow334_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow334 = true := by
  decide +kernel

private def seedRow335 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨335, by decide +kernel⟩

private theorem seedRow335_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow335 = true := by
  decide +kernel

private def seedRow336 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨336, by decide +kernel⟩

private theorem seedRow336_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow336 = true := by
  decide +kernel

private def seedRow337 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨337, by decide +kernel⟩

private theorem seedRow337_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow337 = true := by
  decide +kernel

private def seedRow338 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨338, by decide +kernel⟩

private theorem seedRow338_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow338 = true := by
  decide +kernel

private def seedRow339 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨339, by decide +kernel⟩

private theorem seedRow339_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow339 = true := by
  decide +kernel

theorem firstNear_suffix_slice_069 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 332).take 8).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow332_checked
  · exact seedRow333_checked
  · exact seedRow334_checked
  · exact seedRow335_checked
  · exact seedRow336_checked
  · exact seedRow337_checked
  · exact seedRow338_checked
  · exact seedRow339_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
