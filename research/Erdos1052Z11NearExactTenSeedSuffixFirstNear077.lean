import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow374 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨374, by decide +kernel⟩

private theorem seedRow374_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow374 = true := by
  decide +kernel

private def seedRow375 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨375, by decide +kernel⟩

private theorem seedRow375_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow375 = true := by
  decide +kernel

private def seedRow376 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨376, by decide +kernel⟩

private theorem seedRow376_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow376 = true := by
  decide +kernel

private def seedRow377 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨377, by decide +kernel⟩

private theorem seedRow377_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow377 = true := by
  decide +kernel

private def seedRow378 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨378, by decide +kernel⟩

private theorem seedRow378_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow378 = true := by
  decide +kernel

private def seedRow379 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨379, by decide +kernel⟩

private theorem seedRow379_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow379 = true := by
  decide +kernel

private def seedRow380 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨380, by decide +kernel⟩

private theorem seedRow380_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow380 = true := by
  decide +kernel

private def seedRow381 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨381, by decide +kernel⟩

private theorem seedRow381_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow381).drop 0).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow381) = true := by
  decide +kernel

private theorem seedRow381_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow381).drop 3).take 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow381) = true := by
  decide +kernel

private theorem seedRow381_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow381).drop 10).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow381) = true := by
  decide +kernel

private theorem seedRow381_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow381 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow381).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow381) = true
  refine all_of_verified_fourth_slice seedRow381_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow381).drop 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow381) = true
  refine all_of_verified_fourth_slice seedRow381_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow381).drop 10).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow381) = true
  refine all_of_verified_fourth_slice seedRow381_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow381).drop 14).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow381) = true
  decide +kernel

theorem firstNear_suffix_slice_077 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 374).take 8).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow374_checked
  · exact seedRow375_checked
  · exact seedRow376_checked
  · exact seedRow377_checked
  · exact seedRow378_checked
  · exact seedRow379_checked
  · exact seedRow380_checked
  · exact seedRow381_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
