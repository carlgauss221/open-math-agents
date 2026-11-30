import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow156 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨156, by decide +kernel⟩

private theorem seedRow156_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow156).drop 0).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow156) = true := by
  decide +kernel

private theorem seedRow156_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow156).drop 3).take 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow156) = true := by
  decide +kernel

private theorem seedRow156_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow156 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow156).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow156) = true
  refine all_of_verified_fourth_slice seedRow156_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow156).drop 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow156) = true
  refine all_of_verified_fourth_slice seedRow156_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow156).drop 12).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow156) = true
  decide +kernel

private def seedRow157 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨157, by decide +kernel⟩

private theorem seedRow157_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow157).drop 0).take 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow157) = true := by
  decide +kernel

private theorem seedRow157_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow157).drop 2).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow157) = true := by
  decide +kernel

private theorem seedRow157_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow157).drop 6).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow157) = true := by
  decide +kernel

private theorem seedRow157_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow157 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow157).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow157) = true
  refine all_of_verified_fourth_slice seedRow157_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow157).drop 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow157) = true
  refine all_of_verified_fourth_slice seedRow157_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow157).drop 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow157) = true
  refine all_of_verified_fourth_slice seedRow157_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow157).drop 12).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow157) = true
  decide +kernel

private def seedRow158 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨158, by decide +kernel⟩

private theorem seedRow158_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow158).drop 0).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow158) = true := by
  decide +kernel

private theorem seedRow158_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow158).drop 3).take 8).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow158) = true := by
  decide +kernel

private theorem seedRow158_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow158 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow158).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow158) = true
  refine all_of_verified_fourth_slice seedRow158_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow158).drop 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow158) = true
  refine all_of_verified_fourth_slice seedRow158_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow158).drop 11).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow158) = true
  decide +kernel

theorem firstNear_suffix_slice_035 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 156).take 3).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow156_checked
  · exact seedRow157_checked
  · exact seedRow158_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
