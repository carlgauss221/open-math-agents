import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow166 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨166, by decide +kernel⟩

private theorem seedRow166_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow166 = true := by
  decide +kernel

private def seedRow167 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨167, by decide +kernel⟩

private theorem seedRow167_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow167).drop 0).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow167) = true := by
  decide +kernel

private theorem seedRow167_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow167).drop 3).take 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow167) = true := by
  decide +kernel

private theorem seedRow167_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow167).drop 10).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow167) = true := by
  decide +kernel

private theorem seedRow167_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow167 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow167).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow167) = true
  refine all_of_verified_fourth_slice seedRow167_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow167).drop 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow167) = true
  refine all_of_verified_fourth_slice seedRow167_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow167).drop 10).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow167) = true
  refine all_of_verified_fourth_slice seedRow167_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow167).drop 16).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow167) = true
  decide +kernel

private def seedRow168 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨168, by decide +kernel⟩

private theorem seedRow168_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow168).drop 0).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow168) = true := by
  decide +kernel

private theorem seedRow168_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow168).drop 4).take 8).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow168) = true := by
  decide +kernel

private theorem seedRow168_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow168).drop 12).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow168) = true := by
  decide +kernel

private theorem seedRow168_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow168 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow168).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow168) = true
  refine all_of_verified_fourth_slice seedRow168_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow168).drop 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow168) = true
  refine all_of_verified_fourth_slice seedRow168_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow168).drop 12).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow168) = true
  refine all_of_verified_fourth_slice seedRow168_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow168).drop 16).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow168) = true
  decide +kernel

theorem firstNear_suffix_slice_037 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 166).take 3).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow166_checked
  · exact seedRow167_checked
  · exact seedRow168_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
