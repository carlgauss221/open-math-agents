import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow43 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨43, by decide +kernel⟩

private theorem seedRow43_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow43).drop 0).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow43) = true := by
  decide +kernel

private theorem seedRow43_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow43).drop 4).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow43) = true := by
  decide +kernel

private theorem seedRow43_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow43).drop 7).take 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow43) = true := by
  decide +kernel

private theorem seedRow43_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow43 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow43).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow43) = true
  refine all_of_verified_fourth_slice seedRow43_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow43).drop 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow43) = true
  refine all_of_verified_fourth_slice seedRow43_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow43).drop 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow43) = true
  refine all_of_verified_fourth_slice seedRow43_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow43).drop 14).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow43) = true
  decide +kernel

private def seedRow44 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨44, by decide +kernel⟩

private theorem seedRow44_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow44 = true := by
  decide +kernel

private def seedRow45 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨45, by decide +kernel⟩

private theorem seedRow45_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow45 = true := by
  decide +kernel

private def seedRow46 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨46, by decide +kernel⟩

private theorem seedRow46_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow46).drop 0).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow46) = true := by
  decide +kernel

private theorem seedRow46_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow46).drop 4).take 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow46) = true := by
  decide +kernel

private theorem seedRow46_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow46 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow46).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow46) = true
  refine all_of_verified_fourth_slice seedRow46_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow46).drop 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow46) = true
  refine all_of_verified_fourth_slice seedRow46_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow46).drop 11).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow46) = true
  decide +kernel

theorem firstNear_suffix_slice_009 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 43).take 4).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow43_checked
  · exact seedRow44_checked
  · exact seedRow45_checked
  · exact seedRow46_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
