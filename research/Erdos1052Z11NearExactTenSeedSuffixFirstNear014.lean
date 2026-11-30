import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow69 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨69, by decide +kernel⟩

private theorem seedRow69_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow69).drop 0).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow69) = true := by
  decide +kernel

private theorem seedRow69_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow69).drop 4).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow69) = true := by
  decide +kernel

private theorem seedRow69_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow69).drop 9).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow69) = true := by
  decide +kernel

private theorem seedRow69_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow69 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow69).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow69) = true
  refine all_of_verified_fourth_slice seedRow69_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow69).drop 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow69) = true
  refine all_of_verified_fourth_slice seedRow69_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow69).drop 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow69) = true
  refine all_of_verified_fourth_slice seedRow69_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow69).drop 13).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow69) = true
  decide +kernel

private def seedRow70 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨70, by decide +kernel⟩

private theorem seedRow70_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow70).drop 0).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow70) = true := by
  decide +kernel

private theorem seedRow70_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow70).drop 5).take 8).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow70) = true := by
  decide +kernel

private theorem seedRow70_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow70).drop 13).take 1).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow70) = true := by
  decide +kernel

private theorem seedRow70_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow70 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow70).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow70) = true
  refine all_of_verified_fourth_slice seedRow70_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow70).drop 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow70) = true
  refine all_of_verified_fourth_slice seedRow70_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow70).drop 13).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow70) = true
  refine all_of_verified_fourth_slice seedRow70_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow70).drop 14).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow70) = true
  decide +kernel

private def seedRow71 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨71, by decide +kernel⟩

private theorem seedRow71_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow71 = true := by
  decide +kernel

private def seedRow72 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨72, by decide +kernel⟩

private theorem seedRow72_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow72 = true := by
  decide +kernel

theorem firstNear_suffix_slice_014 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 69).take 4).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow69_checked
  · exact seedRow70_checked
  · exact seedRow71_checked
  · exact seedRow72_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
