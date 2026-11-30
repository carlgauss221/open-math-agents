import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow403 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨403, by decide +kernel⟩

private theorem seedRow403_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow403 = true := by
  decide +kernel

private def seedRow404 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨404, by decide +kernel⟩

private theorem seedRow404_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow404 = true := by
  decide +kernel

private def seedRow405 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨405, by decide +kernel⟩

private theorem seedRow405_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow405 = true := by
  decide +kernel

private def seedRow406 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨406, by decide +kernel⟩

private theorem seedRow406_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow406 = true := by
  decide +kernel

private def seedRow407 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨407, by decide +kernel⟩

private theorem seedRow407_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow407).drop 0).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow407) = true := by
  decide +kernel

private theorem seedRow407_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow407).drop 4).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow407) = true := by
  decide +kernel

private theorem seedRow407_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow407).drop 10).take 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow407) = true := by
  decide +kernel

private theorem seedRow407_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow407 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow407).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow407) = true
  refine all_of_verified_fourth_slice seedRow407_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow407).drop 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow407) = true
  refine all_of_verified_fourth_slice seedRow407_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow407).drop 10).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow407) = true
  refine all_of_verified_fourth_slice seedRow407_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow407).drop 19).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow407) = true
  decide +kernel

private def seedRow408 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨408, by decide +kernel⟩

private theorem seedRow408_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow408).drop 0).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow408) = true := by
  decide +kernel

private theorem seedRow408_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow408).drop 4).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow408) = true := by
  decide +kernel

private theorem seedRow408_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow408).drop 10).take 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow408) = true := by
  decide +kernel

private theorem seedRow408_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow408 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow408).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow408) = true
  refine all_of_verified_fourth_slice seedRow408_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow408).drop 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow408) = true
  refine all_of_verified_fourth_slice seedRow408_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow408).drop 10).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow408) = true
  refine all_of_verified_fourth_slice seedRow408_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow408).drop 17).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow408) = true
  decide +kernel

theorem firstNear_suffix_slice_081 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 403).take 6).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow403_checked
  · exact seedRow404_checked
  · exact seedRow405_checked
  · exact seedRow406_checked
  · exact seedRow407_checked
  · exact seedRow408_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
