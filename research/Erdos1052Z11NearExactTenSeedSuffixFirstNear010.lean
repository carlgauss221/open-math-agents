import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow47 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨47, by decide +kernel⟩

private theorem seedRow47_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow47 = true := by
  decide +kernel

private def seedRow48 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨48, by decide +kernel⟩

private theorem seedRow48_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow48 = true := by
  decide +kernel

private def seedRow49 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨49, by decide +kernel⟩

private theorem seedRow49_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow49 = true := by
  decide +kernel

private def seedRow50 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨50, by decide +kernel⟩

private theorem seedRow50_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow50 = true := by
  decide +kernel

private def seedRow51 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨51, by decide +kernel⟩

private theorem seedRow51_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow51 = true := by
  decide +kernel

private def seedRow52 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨52, by decide +kernel⟩

private theorem seedRow52_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow52).drop 0).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow52) = true := by
  decide +kernel

private theorem seedRow52_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow52).drop 6).take 8).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow52) = true := by
  decide +kernel

private theorem seedRow52_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow52).drop 14).take 1).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow52) = true := by
  decide +kernel

private theorem seedRow52_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow52 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow52).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow52) = true
  refine all_of_verified_fourth_slice seedRow52_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow52).drop 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow52) = true
  refine all_of_verified_fourth_slice seedRow52_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow52).drop 14).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow52) = true
  refine all_of_verified_fourth_slice seedRow52_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow52).drop 15).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow52) = true
  decide +kernel

private def seedRow53 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨53, by decide +kernel⟩

private theorem seedRow53_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow53).drop 0).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow53) = true := by
  decide +kernel

private theorem seedRow53_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow53).drop 3).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow53) = true := by
  decide +kernel

private theorem seedRow53_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow53).drop 7).take 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow53) = true := by
  decide +kernel

private theorem seedRow53_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow53 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow53).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow53) = true
  refine all_of_verified_fourth_slice seedRow53_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow53).drop 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow53) = true
  refine all_of_verified_fourth_slice seedRow53_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow53).drop 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow53) = true
  refine all_of_verified_fourth_slice seedRow53_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow53).drop 14).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow53) = true
  decide +kernel

theorem firstNear_suffix_slice_010 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 47).take 7).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow47_checked
  · exact seedRow48_checked
  · exact seedRow49_checked
  · exact seedRow50_checked
  · exact seedRow51_checked
  · exact seedRow52_checked
  · exact seedRow53_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
