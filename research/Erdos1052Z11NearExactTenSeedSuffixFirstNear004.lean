import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow11 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨11, by decide +kernel⟩

private theorem seedRow11_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow11).drop 0).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow11) = true := by
  decide +kernel

private theorem seedRow11_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow11).drop 3).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow11) = true := by
  decide +kernel

private theorem seedRow11_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow11).drop 6).take 11).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow11) = true := by
  decide +kernel

private theorem seedRow11_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow11 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow11).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow11) = true
  refine all_of_verified_fourth_slice seedRow11_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow11).drop 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow11) = true
  refine all_of_verified_fourth_slice seedRow11_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow11).drop 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow11) = true
  refine all_of_verified_fourth_slice seedRow11_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow11).drop 17).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow11) = true
  decide +kernel

private def seedRow12 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨12, by decide +kernel⟩

private theorem seedRow12_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow12 = true := by
  decide +kernel

private def seedRow13 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨13, by decide +kernel⟩

private theorem seedRow13_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow13 = true := by
  decide +kernel

private def seedRow14 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨14, by decide +kernel⟩

private theorem seedRow14_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow14 = true := by
  decide +kernel

private def seedRow15 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨15, by decide +kernel⟩

private theorem seedRow15_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow15 = true := by
  decide +kernel

private def seedRow16 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨16, by decide +kernel⟩

private theorem seedRow16_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow16 = true := by
  decide +kernel

theorem firstNear_suffix_slice_004 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 11).take 6).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow11_checked
  · exact seedRow12_checked
  · exact seedRow13_checked
  · exact seedRow14_checked
  · exact seedRow15_checked
  · exact seedRow16_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
