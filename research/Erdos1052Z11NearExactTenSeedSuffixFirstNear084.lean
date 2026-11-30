import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow420 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨420, by decide +kernel⟩

private theorem seedRow420_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow420).drop 0).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow420) = true := by
  decide +kernel

private theorem seedRow420_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow420).drop 4).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow420) = true := by
  decide +kernel

private theorem seedRow420_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow420).drop 9).take 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow420) = true := by
  decide +kernel

private theorem seedRow420_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow420 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow420).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow420) = true
  refine all_of_verified_fourth_slice seedRow420_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow420).drop 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow420) = true
  refine all_of_verified_fourth_slice seedRow420_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow420).drop 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow420) = true
  refine all_of_verified_fourth_slice seedRow420_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow420).drop 18).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow420) = true
  decide +kernel

private def seedRow421 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨421, by decide +kernel⟩

private theorem seedRow421_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow421).drop 0).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow421) = true := by
  decide +kernel

private theorem seedRow421_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow421).drop 5).take 10).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow421) = true := by
  decide +kernel

private theorem seedRow421_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow421).drop 15).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow421) = true := by
  decide +kernel

private theorem seedRow421_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow421 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow421).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow421) = true
  refine all_of_verified_fourth_slice seedRow421_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow421).drop 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow421) = true
  refine all_of_verified_fourth_slice seedRow421_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow421).drop 15).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow421) = true
  refine all_of_verified_fourth_slice seedRow421_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow421).drop 19).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow421) = true
  decide +kernel

private def seedRow422 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨422, by decide +kernel⟩

private theorem seedRow422_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow422 = true := by
  decide +kernel

private def seedRow423 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨423, by decide +kernel⟩

private theorem seedRow423_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow423).drop 0).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow423) = true := by
  decide +kernel

private theorem seedRow423_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow423).drop 3).take 11).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow423) = true := by
  decide +kernel

private theorem seedRow423_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow423).drop 14).take 1).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow423) = true := by
  decide +kernel

private theorem seedRow423_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow423 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow423).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow423) = true
  refine all_of_verified_fourth_slice seedRow423_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow423).drop 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow423) = true
  refine all_of_verified_fourth_slice seedRow423_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow423).drop 14).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow423) = true
  refine all_of_verified_fourth_slice seedRow423_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow423).drop 15).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow423) = true
  decide +kernel

theorem firstNear_suffix_slice_084 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 420).take 4).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow420_checked
  · exact seedRow421_checked
  · exact seedRow422_checked
  · exact seedRow423_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
