import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow17 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨17, by decide +kernel⟩

private theorem seedRow17_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow17).drop 0).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow17) = true := by
  decide +kernel

private theorem seedRow17_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow17).drop 5).take 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow17) = true := by
  decide +kernel

private theorem seedRow17_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow17).drop 12).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow17) = true := by
  decide +kernel

private theorem seedRow17_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow17 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow17).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow17) = true
  refine all_of_verified_fourth_slice seedRow17_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow17).drop 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow17) = true
  refine all_of_verified_fourth_slice seedRow17_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow17).drop 12).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow17) = true
  refine all_of_verified_fourth_slice seedRow17_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow17).drop 17).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow17) = true
  decide +kernel

private def seedRow18 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨18, by decide +kernel⟩

private theorem seedRow18_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow18 = true := by
  decide +kernel

private def seedRow19 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨19, by decide +kernel⟩

private theorem seedRow19_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow19 = true := by
  decide +kernel

private def seedRow20 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨20, by decide +kernel⟩

private theorem seedRow20_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow20 = true := by
  decide +kernel

private def seedRow21 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨21, by decide +kernel⟩

private theorem seedRow21_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow21 = true := by
  decide +kernel

private def seedRow22 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨22, by decide +kernel⟩

private theorem seedRow22_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow22 = true := by
  decide +kernel

private def seedRow23 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨23, by decide +kernel⟩

private theorem seedRow23_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow23 = true := by
  decide +kernel

theorem firstNear_suffix_slice_005 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 17).take 7).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow17_checked
  · exact seedRow18_checked
  · exact seedRow19_checked
  · exact seedRow20_checked
  · exact seedRow21_checked
  · exact seedRow22_checked
  · exact seedRow23_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
