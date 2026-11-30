import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow196 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨196, by decide +kernel⟩

private theorem seedRow196_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow196).drop 0).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow196) = true := by
  decide +kernel

private theorem seedRow196_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow196).drop 3).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow196) = true := by
  decide +kernel

private theorem seedRow196_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow196).drop 6).take 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow196) = true := by
  decide +kernel

private theorem seedRow196_part3 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow196).drop 15).take 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow196) = true := by
  decide +kernel

private theorem seedRow196_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow196 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow196).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow196) = true
  refine all_of_verified_fourth_slice seedRow196_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow196).drop 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow196) = true
  refine all_of_verified_fourth_slice seedRow196_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow196).drop 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow196) = true
  refine all_of_verified_fourth_slice seedRow196_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow196).drop 15).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow196) = true
  refine all_of_verified_fourth_slice seedRow196_part3 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow196).drop 17).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow196) = true
  decide +kernel

private def seedRow197 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨197, by decide +kernel⟩

private theorem seedRow197_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow197 = true := by
  decide +kernel

private def seedRow198 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨198, by decide +kernel⟩

private theorem seedRow198_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow198 = true := by
  decide +kernel

private def seedRow199 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨199, by decide +kernel⟩

private theorem seedRow199_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow199 = true := by
  decide +kernel

theorem firstNear_suffix_slice_044 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 196).take 4).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow196_checked
  · exact seedRow197_checked
  · exact seedRow198_checked
  · exact seedRow199_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
