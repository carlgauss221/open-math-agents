import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow174 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨174, by decide +kernel⟩

private theorem seedRow174_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow174).drop 0).take 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow174) = true := by
  decide +kernel

private theorem seedRow174_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow174).drop 4).take 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow174) = true := by
  decide +kernel

private theorem seedRow174_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow174).drop 8).take 7).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow174) = true := by
  decide +kernel

private theorem seedRow174_part3 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow174).drop 15).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow174) = true := by
  decide +kernel

private theorem seedRow174_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow174 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow174).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow174) = true
  refine all_of_verified_fourth_slice seedRow174_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow174).drop 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow174) = true
  refine all_of_verified_fourth_slice seedRow174_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow174).drop 8).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow174) = true
  refine all_of_verified_fourth_slice seedRow174_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow174).drop 15).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow174) = true
  refine all_of_verified_fourth_slice seedRow174_part3 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow174).drop 18).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow174) = true
  decide +kernel

theorem firstFarther_suffix_slice_036 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 174).take 1).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow174_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
