import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow210 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨210, by decide +kernel⟩

private theorem seedRow210_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow210).drop 0).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow210) = true := by
  decide +kernel

private theorem seedRow210_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow210).drop 5).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow210) = true := by
  decide +kernel

private theorem seedRow210_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow210).drop 9).take 10).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow210) = true := by
  decide +kernel

private theorem seedRow210_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow210 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow210).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow210) = true
  refine all_of_verified_fourth_slice seedRow210_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow210).drop 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow210) = true
  refine all_of_verified_fourth_slice seedRow210_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow210).drop 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow210) = true
  refine all_of_verified_fourth_slice seedRow210_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow210).drop 19).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow210) = true
  decide +kernel

private def seedRow211 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨211, by decide +kernel⟩

private theorem seedRow211_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow211).drop 0).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow211) = true := by
  decide +kernel

private theorem seedRow211_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow211).drop 5).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow211) = true := by
  decide +kernel

private theorem seedRow211_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow211).drop 10).take 8).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow211) = true := by
  decide +kernel

private theorem seedRow211_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow211 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow211).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow211) = true
  refine all_of_verified_fourth_slice seedRow211_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow211).drop 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow211) = true
  refine all_of_verified_fourth_slice seedRow211_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow211).drop 10).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow211) = true
  refine all_of_verified_fourth_slice seedRow211_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow211).drop 18).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow211) = true
  decide +kernel

private def seedRow212 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨212, by decide +kernel⟩

private theorem seedRow212_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow212 = true := by
  decide +kernel

private def seedRow213 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨213, by decide +kernel⟩

private theorem seedRow213_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow213 = true := by
  decide +kernel

theorem firstNear_suffix_slice_047 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 210).take 4).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow210_checked
  · exact seedRow211_checked
  · exact seedRow212_checked
  · exact seedRow213_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
