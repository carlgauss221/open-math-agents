import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow173 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨173, by decide +kernel⟩

private theorem seedRow173_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow173 = true := by
  decide +kernel

private def seedRow174 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨174, by decide +kernel⟩

private theorem seedRow174_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow174 = true := by
  decide +kernel

private def seedRow175 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨175, by decide +kernel⟩

private theorem seedRow175_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow175 = true := by
  decide +kernel

private def seedRow176 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨176, by decide +kernel⟩

private theorem seedRow176_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow176 = true := by
  decide +kernel

private def seedRow177 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨177, by decide +kernel⟩

private theorem seedRow177_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow177 = true := by
  decide +kernel

private def seedRow178 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨178, by decide +kernel⟩

private theorem seedRow178_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow178).drop 0).take 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow178) = true := by
  decide +kernel

private theorem seedRow178_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow178).drop 2).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow178) = true := by
  decide +kernel

private theorem seedRow178_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow178).drop 6).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow178) = true := by
  decide +kernel

private theorem seedRow178_part3 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow178).drop 9).take 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow178) = true := by
  decide +kernel

private theorem seedRow178_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow178 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow178).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow178) = true
  refine all_of_verified_fourth_slice seedRow178_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow178).drop 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow178) = true
  refine all_of_verified_fourth_slice seedRow178_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow178).drop 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow178) = true
  refine all_of_verified_fourth_slice seedRow178_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow178).drop 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow178) = true
  refine all_of_verified_fourth_slice seedRow178_part3 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow178).drop 16).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow178) = true
  decide +kernel

private def seedRow179 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨179, by decide +kernel⟩

private theorem seedRow179_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow179).drop 0).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow179) = true := by
  decide +kernel

private theorem seedRow179_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow179).drop 6).take 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow179) = true := by
  decide +kernel

private theorem seedRow179_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow179).drop 13).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow179) = true := by
  decide +kernel

private theorem seedRow179_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow179 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow179).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow179) = true
  refine all_of_verified_fourth_slice seedRow179_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow179).drop 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow179) = true
  refine all_of_verified_fourth_slice seedRow179_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow179).drop 13).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow179) = true
  refine all_of_verified_fourth_slice seedRow179_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow179).drop 19).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow179) = true
  decide +kernel

theorem firstNear_suffix_slice_039 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 173).take 7).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow173_checked
  · exact seedRow174_checked
  · exact seedRow175_checked
  · exact seedRow176_checked
  · exact seedRow177_checked
  · exact seedRow178_checked
  · exact seedRow179_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
