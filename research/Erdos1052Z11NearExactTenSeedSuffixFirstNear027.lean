import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow131 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨131, by decide +kernel⟩

private theorem seedRow131_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow131).drop 0).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow131) = true := by
  decide +kernel

private theorem seedRow131_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow131).drop 3).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow131) = true := by
  decide +kernel

private theorem seedRow131_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow131).drop 9).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow131) = true := by
  decide +kernel

private theorem seedRow131_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow131 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow131).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow131) = true
  refine all_of_verified_fourth_slice seedRow131_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow131).drop 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow131) = true
  refine all_of_verified_fourth_slice seedRow131_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow131).drop 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow131) = true
  refine all_of_verified_fourth_slice seedRow131_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow131).drop 15).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow131) = true
  decide +kernel

private def seedRow132 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨132, by decide +kernel⟩

private theorem seedRow132_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow132).drop 0).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow132) = true := by
  decide +kernel

private theorem seedRow132_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow132).drop 5).take 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow132) = true := by
  decide +kernel

private theorem seedRow132_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow132 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow132).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow132) = true
  refine all_of_verified_fourth_slice seedRow132_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow132).drop 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow132) = true
  refine all_of_verified_fourth_slice seedRow132_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow132).drop 14).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow132) = true
  decide +kernel

private def seedRow133 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨133, by decide +kernel⟩

private theorem seedRow133_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow133 = true := by
  decide +kernel

private def seedRow134 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨134, by decide +kernel⟩

private theorem seedRow134_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow134 = true := by
  decide +kernel

private def seedRow135 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨135, by decide +kernel⟩

private theorem seedRow135_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow135 = true := by
  decide +kernel

private def seedRow136 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨136, by decide +kernel⟩

private theorem seedRow136_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow136 = true := by
  decide +kernel

theorem firstNear_suffix_slice_027 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 131).take 6).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow131_checked
  · exact seedRow132_checked
  · exact seedRow133_checked
  · exact seedRow134_checked
  · exact seedRow135_checked
  · exact seedRow136_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
