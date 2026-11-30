import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow83 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨83, by decide +kernel⟩

private theorem seedRow83_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow83 = true := by
  decide +kernel

private def seedRow84 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨84, by decide +kernel⟩

private theorem seedRow84_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow84 = true := by
  decide +kernel

private def seedRow85 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨85, by decide +kernel⟩

private theorem seedRow85_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow85 = true := by
  decide +kernel

private def seedRow86 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨86, by decide +kernel⟩

private theorem seedRow86_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow86 = true := by
  decide +kernel

private def seedRow87 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨87, by decide +kernel⟩

private theorem seedRow87_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow87).drop 0).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow87) = true := by
  decide +kernel

private theorem seedRow87_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow87).drop 3).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow87) = true := by
  decide +kernel

private theorem seedRow87_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow87).drop 7).take 8).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow87) = true := by
  decide +kernel

private theorem seedRow87_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow87 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow87).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow87) = true
  refine all_of_verified_fourth_slice seedRow87_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow87).drop 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow87) = true
  refine all_of_verified_fourth_slice seedRow87_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow87).drop 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow87) = true
  refine all_of_verified_fourth_slice seedRow87_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow87).drop 15).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow87) = true
  decide +kernel

private def seedRow88 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨88, by decide +kernel⟩

private theorem seedRow88_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow88).drop 0).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow88) = true := by
  decide +kernel

private theorem seedRow88_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow88).drop 4).take 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow88) = true := by
  decide +kernel

private theorem seedRow88_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow88).drop 11).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow88) = true := by
  decide +kernel

private theorem seedRow88_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow88 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow88).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow88) = true
  refine all_of_verified_fourth_slice seedRow88_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow88).drop 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow88) = true
  refine all_of_verified_fourth_slice seedRow88_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow88).drop 11).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow88) = true
  refine all_of_verified_fourth_slice seedRow88_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow88).drop 17).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow88) = true
  decide +kernel

theorem firstNear_suffix_slice_018 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 83).take 6).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow83_checked
  · exact seedRow84_checked
  · exact seedRow85_checked
  · exact seedRow86_checked
  · exact seedRow87_checked
  · exact seedRow88_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
