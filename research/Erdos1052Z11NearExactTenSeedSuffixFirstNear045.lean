import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow200 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨200, by decide +kernel⟩

private theorem seedRow200_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow200 = true := by
  decide +kernel

private def seedRow201 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨201, by decide +kernel⟩

private theorem seedRow201_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow201 = true := by
  decide +kernel

private def seedRow202 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨202, by decide +kernel⟩

private theorem seedRow202_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow202 = true := by
  decide +kernel

private def seedRow203 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨203, by decide +kernel⟩

private theorem seedRow203_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow203 = true := by
  decide +kernel

private def seedRow204 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨204, by decide +kernel⟩

private theorem seedRow204_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow204 = true := by
  decide +kernel

private def seedRow205 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨205, by decide +kernel⟩

private theorem seedRow205_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow205 = true := by
  decide +kernel

private def seedRow206 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨206, by decide +kernel⟩

private theorem seedRow206_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow206).drop 0).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow206) = true := by
  decide +kernel

private theorem seedRow206_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow206).drop 5).take 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow206) = true := by
  decide +kernel

private theorem seedRow206_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow206).drop 14).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow206) = true := by
  decide +kernel

private theorem seedRow206_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow206 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow206).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow206) = true
  refine all_of_verified_fourth_slice seedRow206_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow206).drop 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow206) = true
  refine all_of_verified_fourth_slice seedRow206_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow206).drop 14).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow206) = true
  refine all_of_verified_fourth_slice seedRow206_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow206).drop 18).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow206) = true
  decide +kernel

theorem firstNear_suffix_slice_045 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 200).take 7).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow200_checked
  · exact seedRow201_checked
  · exact seedRow202_checked
  · exact seedRow203_checked
  · exact seedRow204_checked
  · exact seedRow205_checked
  · exact seedRow206_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
