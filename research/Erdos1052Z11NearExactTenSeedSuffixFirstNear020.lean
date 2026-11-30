import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow97 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨97, by decide +kernel⟩

private theorem seedRow97_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow97).drop 0).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow97) = true := by
  decide +kernel

private theorem seedRow97_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow97).drop 3).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow97) = true := by
  decide +kernel

private theorem seedRow97_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow97).drop 7).take 8).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow97) = true := by
  decide +kernel

private theorem seedRow97_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow97 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow97).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow97) = true
  refine all_of_verified_fourth_slice seedRow97_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow97).drop 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow97) = true
  refine all_of_verified_fourth_slice seedRow97_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow97).drop 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow97) = true
  refine all_of_verified_fourth_slice seedRow97_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow97).drop 15).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow97) = true
  decide +kernel

private def seedRow98 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨98, by decide +kernel⟩

private theorem seedRow98_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow98).drop 0).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow98) = true := by
  decide +kernel

private theorem seedRow98_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow98).drop 4).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow98) = true := by
  decide +kernel

private theorem seedRow98_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow98).drop 10).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow98) = true := by
  decide +kernel

private theorem seedRow98_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow98 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow98).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow98) = true
  refine all_of_verified_fourth_slice seedRow98_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow98).drop 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow98) = true
  refine all_of_verified_fourth_slice seedRow98_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow98).drop 10).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow98) = true
  refine all_of_verified_fourth_slice seedRow98_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow98).drop 14).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow98) = true
  decide +kernel

theorem firstNear_suffix_slice_020 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 97).take 2).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow97_checked
  · exact seedRow98_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
