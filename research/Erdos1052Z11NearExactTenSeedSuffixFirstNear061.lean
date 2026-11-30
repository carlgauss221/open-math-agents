import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow298 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨298, by decide +kernel⟩

private theorem seedRow298_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow298 = true := by
  decide +kernel

private def seedRow299 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨299, by decide +kernel⟩

private theorem seedRow299_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow299).drop 0).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow299) = true := by
  decide +kernel

private theorem seedRow299_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow299).drop 5).take 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow299) = true := by
  decide +kernel

private theorem seedRow299_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow299).drop 12).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow299) = true := by
  decide +kernel

private theorem seedRow299_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow299 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow299).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow299) = true
  refine all_of_verified_fourth_slice seedRow299_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow299).drop 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow299) = true
  refine all_of_verified_fourth_slice seedRow299_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow299).drop 12).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow299) = true
  refine all_of_verified_fourth_slice seedRow299_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow299).drop 18).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow299) = true
  decide +kernel

private def seedRow300 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨300, by decide +kernel⟩

private theorem seedRow300_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow300).drop 0).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow300) = true := by
  decide +kernel

private theorem seedRow300_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow300).drop 5).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow300) = true := by
  decide +kernel

private theorem seedRow300_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow300).drop 11).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow300) = true := by
  decide +kernel

private theorem seedRow300_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow300 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow300).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow300) = true
  refine all_of_verified_fourth_slice seedRow300_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow300).drop 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow300) = true
  refine all_of_verified_fourth_slice seedRow300_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow300).drop 11).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow300) = true
  refine all_of_verified_fourth_slice seedRow300_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow300).drop 17).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow300) = true
  decide +kernel

private def seedRow301 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨301, by decide +kernel⟩

private theorem seedRow301_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow301 = true := by
  decide +kernel

theorem firstNear_suffix_slice_061 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 298).take 4).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow298_checked
  · exact seedRow299_checked
  · exact seedRow300_checked
  · exact seedRow301_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
