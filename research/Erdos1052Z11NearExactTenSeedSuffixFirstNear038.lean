import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow169 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨169, by decide +kernel⟩

private theorem seedRow169_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow169).drop 0).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow169) = true := by
  decide +kernel

private theorem seedRow169_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow169).drop 3).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow169) = true := by
  decide +kernel

private theorem seedRow169_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow169).drop 8).take 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow169) = true := by
  decide +kernel

private theorem seedRow169_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow169 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow169).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow169) = true
  refine all_of_verified_fourth_slice seedRow169_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow169).drop 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow169) = true
  refine all_of_verified_fourth_slice seedRow169_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow169).drop 8).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow169) = true
  refine all_of_verified_fourth_slice seedRow169_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow169).drop 17).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow169) = true
  decide +kernel

private def seedRow170 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨170, by decide +kernel⟩

private theorem seedRow170_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow170).drop 0).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow170) = true := by
  decide +kernel

private theorem seedRow170_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow170).drop 4).take 10).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow170) = true := by
  decide +kernel

private theorem seedRow170_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow170 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow170).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow170) = true
  refine all_of_verified_fourth_slice seedRow170_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow170).drop 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow170) = true
  refine all_of_verified_fourth_slice seedRow170_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow170).drop 14).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow170) = true
  decide +kernel

private def seedRow171 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨171, by decide +kernel⟩

private theorem seedRow171_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow171 = true := by
  decide +kernel

private def seedRow172 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨172, by decide +kernel⟩

private theorem seedRow172_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow172 = true := by
  decide +kernel

theorem firstNear_suffix_slice_038 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 169).take 4).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow169_checked
  · exact seedRow170_checked
  · exact seedRow171_checked
  · exact seedRow172_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
