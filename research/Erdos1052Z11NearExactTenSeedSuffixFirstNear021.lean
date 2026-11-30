import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow99 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨99, by decide +kernel⟩

private theorem seedRow99_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow99).drop 0).take 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow99) = true := by
  decide +kernel

private theorem seedRow99_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow99).drop 2).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow99) = true := by
  decide +kernel

private theorem seedRow99_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow99).drop 8).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow99) = true := by
  decide +kernel

private theorem seedRow99_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow99 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow99).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow99) = true
  refine all_of_verified_fourth_slice seedRow99_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow99).drop 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow99) = true
  refine all_of_verified_fourth_slice seedRow99_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow99).drop 8).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow99) = true
  refine all_of_verified_fourth_slice seedRow99_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow99).drop 14).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow99) = true
  decide +kernel

private def seedRow100 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨100, by decide +kernel⟩

private theorem seedRow100_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow100 = true := by
  decide +kernel

private def seedRow101 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨101, by decide +kernel⟩

private theorem seedRow101_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow101).drop 0).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow101) = true := by
  decide +kernel

private theorem seedRow101_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow101).drop 5).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow101) = true := by
  decide +kernel

private theorem seedRow101_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow101).drop 10).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow101) = true := by
  decide +kernel

private theorem seedRow101_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow101 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow101).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow101) = true
  refine all_of_verified_fourth_slice seedRow101_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow101).drop 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow101) = true
  refine all_of_verified_fourth_slice seedRow101_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow101).drop 10).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow101) = true
  refine all_of_verified_fourth_slice seedRow101_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow101).drop 13).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow101) = true
  decide +kernel

theorem firstNear_suffix_slice_021 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 99).take 3).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow99_checked
  · exact seedRow100_checked
  · exact seedRow101_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
