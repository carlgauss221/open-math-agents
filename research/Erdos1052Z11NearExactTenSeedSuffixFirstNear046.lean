import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow207 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨207, by decide +kernel⟩

private theorem seedRow207_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow207).drop 0).take 1).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow207) = true := by
  decide +kernel

private theorem seedRow207_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow207).drop 1).take 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow207) = true := by
  decide +kernel

private theorem seedRow207_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow207).drop 3).take 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow207) = true := by
  decide +kernel

private theorem seedRow207_part3 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow207).drop 12).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow207) = true := by
  decide +kernel

private theorem seedRow207_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow207 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow207).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow207) = true
  refine all_of_verified_fourth_slice seedRow207_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow207).drop 1).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow207) = true
  refine all_of_verified_fourth_slice seedRow207_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow207).drop 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow207) = true
  refine all_of_verified_fourth_slice seedRow207_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow207).drop 12).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow207) = true
  refine all_of_verified_fourth_slice seedRow207_part3 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow207).drop 16).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow207) = true
  decide +kernel

private def seedRow208 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨208, by decide +kernel⟩

private theorem seedRow208_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow208).drop 0).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow208) = true := by
  decide +kernel

private theorem seedRow208_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow208).drop 4).take 10).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow208) = true := by
  decide +kernel

private theorem seedRow208_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow208).drop 14).take 1).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow208) = true := by
  decide +kernel

private theorem seedRow208_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow208 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow208).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow208) = true
  refine all_of_verified_fourth_slice seedRow208_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow208).drop 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow208) = true
  refine all_of_verified_fourth_slice seedRow208_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow208).drop 14).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow208) = true
  refine all_of_verified_fourth_slice seedRow208_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow208).drop 15).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow208) = true
  decide +kernel

private def seedRow209 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨209, by decide +kernel⟩

private theorem seedRow209_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow209).drop 0).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow209) = true := by
  decide +kernel

private theorem seedRow209_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow209).drop 6).take 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow209) = true := by
  decide +kernel

private theorem seedRow209_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow209).drop 15).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow209) = true := by
  decide +kernel

private theorem seedRow209_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow209 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow209).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow209) = true
  refine all_of_verified_fourth_slice seedRow209_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow209).drop 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow209) = true
  refine all_of_verified_fourth_slice seedRow209_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow209).drop 15).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow209) = true
  refine all_of_verified_fourth_slice seedRow209_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow209).drop 20).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow209) = true
  decide +kernel

theorem firstNear_suffix_slice_046 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 207).take 3).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow207_checked
  · exact seedRow208_checked
  · exact seedRow209_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
