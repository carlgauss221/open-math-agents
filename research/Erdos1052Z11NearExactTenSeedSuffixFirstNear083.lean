import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow412 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨412, by decide +kernel⟩

private theorem seedRow412_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow412).drop 0).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow412) = true := by
  decide +kernel

private theorem seedRow412_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow412).drop 3).take 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow412) = true := by
  decide +kernel

private theorem seedRow412_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow412).drop 10).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow412) = true := by
  decide +kernel

private theorem seedRow412_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow412 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow412).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow412) = true
  refine all_of_verified_fourth_slice seedRow412_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow412).drop 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow412) = true
  refine all_of_verified_fourth_slice seedRow412_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow412).drop 10).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow412) = true
  refine all_of_verified_fourth_slice seedRow412_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow412).drop 13).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow412) = true
  decide +kernel

private def seedRow413 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨413, by decide +kernel⟩

private theorem seedRow413_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow413 = true := by
  decide +kernel

private def seedRow414 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨414, by decide +kernel⟩

private theorem seedRow414_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow414 = true := by
  decide +kernel

private def seedRow415 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨415, by decide +kernel⟩

private theorem seedRow415_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow415 = true := by
  decide +kernel

private def seedRow416 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨416, by decide +kernel⟩

private theorem seedRow416_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow416 = true := by
  decide +kernel

private def seedRow417 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨417, by decide +kernel⟩

private theorem seedRow417_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow417 = true := by
  decide +kernel

private def seedRow418 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨418, by decide +kernel⟩

private theorem seedRow418_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow418 = true := by
  decide +kernel

private def seedRow419 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨419, by decide +kernel⟩

private theorem seedRow419_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow419).drop 0).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow419) = true := by
  decide +kernel

private theorem seedRow419_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow419).drop 5).take 8).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow419) = true := by
  decide +kernel

private theorem seedRow419_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow419).drop 13).take 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow419) = true := by
  decide +kernel

private theorem seedRow419_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow419 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow419).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow419) = true
  refine all_of_verified_fourth_slice seedRow419_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow419).drop 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow419) = true
  refine all_of_verified_fourth_slice seedRow419_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow419).drop 13).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow419) = true
  refine all_of_verified_fourth_slice seedRow419_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow419).drop 20).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow419) = true
  decide +kernel

theorem firstNear_suffix_slice_083 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 412).take 8).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow412_checked
  · exact seedRow413_checked
  · exact seedRow414_checked
  · exact seedRow415_checked
  · exact seedRow416_checked
  · exact seedRow417_checked
  · exact seedRow418_checked
  · exact seedRow419_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
