import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow399 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨399, by decide +kernel⟩

private theorem seedRow399_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow399).drop 0).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow399) = true := by
  decide +kernel

private theorem seedRow399_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow399).drop 4).take 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow399) = true := by
  decide +kernel

private theorem seedRow399_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow399).drop 11).take 8).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow399) = true := by
  decide +kernel

private theorem seedRow399_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow399 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow399).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow399) = true
  refine all_of_verified_fourth_slice seedRow399_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow399).drop 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow399) = true
  refine all_of_verified_fourth_slice seedRow399_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow399).drop 11).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow399) = true
  refine all_of_verified_fourth_slice seedRow399_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow399).drop 19).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow399) = true
  decide +kernel

private def seedRow400 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨400, by decide +kernel⟩

private theorem seedRow400_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow400 = true := by
  decide +kernel

private def seedRow401 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨401, by decide +kernel⟩

private theorem seedRow401_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow401).drop 0).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow401) = true := by
  decide +kernel

private theorem seedRow401_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow401).drop 4).take 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow401) = true := by
  decide +kernel

private theorem seedRow401_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow401).drop 13).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow401) = true := by
  decide +kernel

private theorem seedRow401_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow401 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow401).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow401) = true
  refine all_of_verified_fourth_slice seedRow401_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow401).drop 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow401) = true
  refine all_of_verified_fourth_slice seedRow401_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow401).drop 13).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow401) = true
  refine all_of_verified_fourth_slice seedRow401_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow401).drop 17).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow401) = true
  decide +kernel

private def seedRow402 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨402, by decide +kernel⟩

private theorem seedRow402_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow402 = true := by
  decide +kernel

theorem firstNear_suffix_slice_080 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 399).take 4).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow399_checked
  · exact seedRow400_checked
  · exact seedRow401_checked
  · exact seedRow402_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
