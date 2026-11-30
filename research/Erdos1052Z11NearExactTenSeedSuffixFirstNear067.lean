import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow326 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨326, by decide +kernel⟩

private theorem seedRow326_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow326 = true := by
  decide +kernel

private def seedRow327 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨327, by decide +kernel⟩

private theorem seedRow327_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow327).drop 0).take 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow327) = true := by
  decide +kernel

private theorem seedRow327_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow327).drop 2).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow327) = true := by
  decide +kernel

private theorem seedRow327_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow327).drop 6).take 10).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow327) = true := by
  decide +kernel

private theorem seedRow327_part3 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow327).drop 16).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow327) = true := by
  decide +kernel

private theorem seedRow327_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow327 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow327).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow327) = true
  refine all_of_verified_fourth_slice seedRow327_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow327).drop 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow327) = true
  refine all_of_verified_fourth_slice seedRow327_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow327).drop 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow327) = true
  refine all_of_verified_fourth_slice seedRow327_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow327).drop 16).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow327) = true
  refine all_of_verified_fourth_slice seedRow327_part3 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow327).drop 19).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow327) = true
  decide +kernel

private def seedRow328 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨328, by decide +kernel⟩

private theorem seedRow328_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow328 = true := by
  decide +kernel

theorem firstNear_suffix_slice_067 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 326).take 3).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow326_checked
  · exact seedRow327_checked
  · exact seedRow328_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
