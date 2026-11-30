import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow492 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨492, by decide +kernel⟩

private theorem seedRow492_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow492 = true := by
  decide +kernel

private def seedRow493 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨493, by decide +kernel⟩

private theorem seedRow493_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow493 = true := by
  decide +kernel

private def seedRow494 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨494, by decide +kernel⟩

private theorem seedRow494_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow494 = true := by
  decide +kernel

private def seedRow495 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨495, by decide +kernel⟩

private theorem seedRow495_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow495 = true := by
  decide +kernel

private def seedRow496 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨496, by decide +kernel⟩

private theorem seedRow496_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow496 = true := by
  decide +kernel

private def seedRow497 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨497, by decide +kernel⟩

private theorem seedRow497_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow497 = true := by
  decide +kernel

private def seedRow498 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨498, by decide +kernel⟩

private theorem seedRow498_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow498 = true := by
  decide +kernel

private def seedRow499 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨499, by decide +kernel⟩

private theorem seedRow499_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow499 = true := by
  decide +kernel

private def seedRow500 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨500, by decide +kernel⟩

private theorem seedRow500_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow500 = true := by
  decide +kernel

private def seedRow501 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨501, by decide +kernel⟩

private theorem seedRow501_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow501 = true := by
  decide +kernel

private def seedRow502 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨502, by decide +kernel⟩

private theorem seedRow502_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow502).drop 0).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow502) = true := by
  decide +kernel

private theorem seedRow502_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow502).drop 4).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow502) = true := by
  decide +kernel

private theorem seedRow502_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow502).drop 10).take 8).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow502) = true := by
  decide +kernel

private theorem seedRow502_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow502 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow502).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow502) = true
  refine all_of_verified_fourth_slice seedRow502_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow502).drop 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow502) = true
  refine all_of_verified_fourth_slice seedRow502_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow502).drop 10).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow502) = true
  refine all_of_verified_fourth_slice seedRow502_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow502).drop 18).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow502) = true
  decide +kernel

theorem firstNear_suffix_slice_092 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 492).take 11).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow492_checked
  · exact seedRow493_checked
  · exact seedRow494_checked
  · exact seedRow495_checked
  · exact seedRow496_checked
  · exact seedRow497_checked
  · exact seedRow498_checked
  · exact seedRow499_checked
  · exact seedRow500_checked
  · exact seedRow501_checked
  · exact seedRow502_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
