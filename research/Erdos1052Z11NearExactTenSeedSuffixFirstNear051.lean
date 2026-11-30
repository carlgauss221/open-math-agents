import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow235 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨235, by decide +kernel⟩

private theorem seedRow235_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow235).drop 0).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow235) = true := by
  decide +kernel

private theorem seedRow235_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow235).drop 5).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow235) = true := by
  decide +kernel

private theorem seedRow235_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow235).drop 11).take 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow235) = true := by
  decide +kernel

private theorem seedRow235_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow235 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow235).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow235) = true
  refine all_of_verified_fourth_slice seedRow235_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow235).drop 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow235) = true
  refine all_of_verified_fourth_slice seedRow235_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow235).drop 11).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow235) = true
  refine all_of_verified_fourth_slice seedRow235_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow235).drop 18).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow235) = true
  decide +kernel

private def seedRow236 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨236, by decide +kernel⟩

private theorem seedRow236_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow236 = true := by
  decide +kernel

private def seedRow237 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨237, by decide +kernel⟩

private theorem seedRow237_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow237 = true := by
  decide +kernel

private def seedRow238 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨238, by decide +kernel⟩

private theorem seedRow238_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow238 = true := by
  decide +kernel

private def seedRow239 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨239, by decide +kernel⟩

private theorem seedRow239_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow239 = true := by
  decide +kernel

theorem firstNear_suffix_slice_051 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 235).take 5).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow235_checked
  · exact seedRow236_checked
  · exact seedRow237_checked
  · exact seedRow238_checked
  · exact seedRow239_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
