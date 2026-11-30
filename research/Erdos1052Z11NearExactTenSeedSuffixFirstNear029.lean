import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow139 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨139, by decide +kernel⟩

private theorem seedRow139_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow139).drop 0).take 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow139) = true := by
  decide +kernel

private theorem seedRow139_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow139).drop 2).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow139) = true := by
  decide +kernel

private theorem seedRow139_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow139).drop 8).take 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow139) = true := by
  decide +kernel

private theorem seedRow139_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow139 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow139).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow139) = true
  refine all_of_verified_fourth_slice seedRow139_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow139).drop 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow139) = true
  refine all_of_verified_fourth_slice seedRow139_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow139).drop 8).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow139) = true
  refine all_of_verified_fourth_slice seedRow139_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow139).drop 17).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow139) = true
  decide +kernel

private def seedRow140 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨140, by decide +kernel⟩

private theorem seedRow140_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow140 = true := by
  decide +kernel

private def seedRow141 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨141, by decide +kernel⟩

private theorem seedRow141_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow141 = true := by
  decide +kernel

theorem firstNear_suffix_slice_029 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 139).take 3).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow139_checked
  · exact seedRow140_checked
  · exact seedRow141_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
