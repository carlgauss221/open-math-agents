import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow159 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨159, by decide +kernel⟩

private theorem seedRow159_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow159 = true := by
  decide +kernel

private def seedRow160 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨160, by decide +kernel⟩

private theorem seedRow160_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow160 = true := by
  decide +kernel

private def seedRow161 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨161, by decide +kernel⟩

private theorem seedRow161_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow161 = true := by
  decide +kernel

private def seedRow162 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨162, by decide +kernel⟩

private theorem seedRow162_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow162 = true := by
  decide +kernel

private def seedRow163 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨163, by decide +kernel⟩

private theorem seedRow163_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow163 = true := by
  decide +kernel

private def seedRow164 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨164, by decide +kernel⟩

private theorem seedRow164_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow164).drop 0).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow164) = true := by
  decide +kernel

private theorem seedRow164_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow164).drop 6).take 8).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow164) = true := by
  decide +kernel

private theorem seedRow164_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow164).drop 14).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow164) = true := by
  decide +kernel

private theorem seedRow164_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow164 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow164).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow164) = true
  refine all_of_verified_fourth_slice seedRow164_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow164).drop 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow164) = true
  refine all_of_verified_fourth_slice seedRow164_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow164).drop 14).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow164) = true
  refine all_of_verified_fourth_slice seedRow164_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow164).drop 17).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow164) = true
  decide +kernel

private def seedRow165 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨165, by decide +kernel⟩

private theorem seedRow165_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow165 = true := by
  decide +kernel

theorem firstNear_suffix_slice_036 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 159).take 7).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow159_checked
  · exact seedRow160_checked
  · exact seedRow161_checked
  · exact seedRow162_checked
  · exact seedRow163_checked
  · exact seedRow164_checked
  · exact seedRow165_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
