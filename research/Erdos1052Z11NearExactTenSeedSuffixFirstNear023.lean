import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow110 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨110, by decide +kernel⟩

private theorem seedRow110_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow110).drop 0).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow110) = true := by
  decide +kernel

private theorem seedRow110_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow110).drop 5).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow110) = true := by
  decide +kernel

private theorem seedRow110_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow110).drop 11).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow110) = true := by
  decide +kernel

private theorem seedRow110_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow110 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow110).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow110) = true
  refine all_of_verified_fourth_slice seedRow110_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow110).drop 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow110) = true
  refine all_of_verified_fourth_slice seedRow110_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow110).drop 11).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow110) = true
  refine all_of_verified_fourth_slice seedRow110_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow110).drop 15).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow110) = true
  decide +kernel

private def seedRow111 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨111, by decide +kernel⟩

private theorem seedRow111_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow111 = true := by
  decide +kernel

private def seedRow112 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨112, by decide +kernel⟩

private theorem seedRow112_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow112 = true := by
  decide +kernel

private def seedRow113 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨113, by decide +kernel⟩

private theorem seedRow113_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow113 = true := by
  decide +kernel

private def seedRow114 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨114, by decide +kernel⟩

private theorem seedRow114_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow114 = true := by
  decide +kernel

private def seedRow115 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨115, by decide +kernel⟩

private theorem seedRow115_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow115 = true := by
  decide +kernel

private def seedRow116 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨116, by decide +kernel⟩

private theorem seedRow116_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow116 = true := by
  decide +kernel

theorem firstNear_suffix_slice_023 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 110).take 7).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow110_checked
  · exact seedRow111_checked
  · exact seedRow112_checked
  · exact seedRow113_checked
  · exact seedRow114_checked
  · exact seedRow115_checked
  · exact seedRow116_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
