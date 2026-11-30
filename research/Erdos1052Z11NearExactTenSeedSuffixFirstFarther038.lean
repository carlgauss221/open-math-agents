import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow177 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨177, by decide +kernel⟩

private theorem seedRow177_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow177).drop 0).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow177) = true := by
  decide +kernel

private theorem seedRow177_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow177).drop 3).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow177) = true := by
  decide +kernel

private theorem seedRow177_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow177).drop 6).take 7).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow177) = true := by
  decide +kernel

private theorem seedRow177_part3 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow177).drop 13).take 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow177) = true := by
  decide +kernel

private theorem seedRow177_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow177 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow177).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow177) = true
  refine all_of_verified_fourth_slice seedRow177_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow177).drop 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow177) = true
  refine all_of_verified_fourth_slice seedRow177_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow177).drop 6).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow177) = true
  refine all_of_verified_fourth_slice seedRow177_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow177).drop 13).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow177) = true
  refine all_of_verified_fourth_slice seedRow177_part3 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow177).drop 17).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow177) = true
  decide +kernel

private def seedRow178 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨178, by decide +kernel⟩

private theorem seedRow178_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow178).drop 0).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow178) = true := by
  decide +kernel

private theorem seedRow178_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow178).drop 3).take 9).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow178) = true := by
  decide +kernel

private theorem seedRow178_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow178 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow178).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow178) = true
  refine all_of_verified_fourth_slice seedRow178_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow178).drop 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow178) = true
  refine all_of_verified_fourth_slice seedRow178_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow178).drop 12).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow178) = true
  decide +kernel

private def seedRow179 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨179, by decide +kernel⟩

private theorem seedRow179_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow179 = true := by
  decide +kernel

theorem firstFarther_suffix_slice_038 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 177).take 3).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow177_checked
  · exact seedRow178_checked
  · exact seedRow179_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
