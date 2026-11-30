import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow79 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨79, by decide +kernel⟩

private theorem seedRow79_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow79).drop 0).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow79) = true := by
  decide +kernel

private theorem seedRow79_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow79).drop 3).take 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow79) = true := by
  decide +kernel

private theorem seedRow79_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow79).drop 5).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow79) = true := by
  decide +kernel

private theorem seedRow79_part3 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow79).drop 10).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow79) = true := by
  decide +kernel

private theorem seedRow79_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow79 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow79).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow79) = true
  refine all_of_verified_fourth_slice seedRow79_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow79).drop 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow79) = true
  refine all_of_verified_fourth_slice seedRow79_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow79).drop 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow79) = true
  refine all_of_verified_fourth_slice seedRow79_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow79).drop 10).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow79) = true
  refine all_of_verified_fourth_slice seedRow79_part3 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow79).drop 15).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow79) = true
  decide +kernel

private def seedRow80 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨80, by decide +kernel⟩

private theorem seedRow80_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow80 = true := by
  decide +kernel

private def seedRow81 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨81, by decide +kernel⟩

private theorem seedRow81_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow81 = true := by
  decide +kernel

private def seedRow82 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨82, by decide +kernel⟩

private theorem seedRow82_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow82 = true := by
  decide +kernel

theorem firstNear_suffix_slice_017 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 79).take 4).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow79_checked
  · exact seedRow80_checked
  · exact seedRow81_checked
  · exact seedRow82_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
