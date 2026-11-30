import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow180 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨180, by decide +kernel⟩

private theorem seedRow180_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow180 = true := by
  decide +kernel

private def seedRow181 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨181, by decide +kernel⟩

private theorem seedRow181_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow181 = true := by
  decide +kernel

private def seedRow182 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨182, by decide +kernel⟩

private theorem seedRow182_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow182 = true := by
  decide +kernel

private def seedRow183 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨183, by decide +kernel⟩

private theorem seedRow183_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow183 = true := by
  decide +kernel

private def seedRow184 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨184, by decide +kernel⟩

private theorem seedRow184_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow184).drop 0).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow184) = true := by
  decide +kernel

private theorem seedRow184_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow184).drop 3).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow184) = true := by
  decide +kernel

private theorem seedRow184_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow184).drop 6).take 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow184) = true := by
  decide +kernel

private theorem seedRow184_part3 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow184).drop 10).take 9).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow184) = true := by
  decide +kernel

private theorem seedRow184_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow184 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow184).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow184) = true
  refine all_of_verified_fourth_slice seedRow184_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow184).drop 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow184) = true
  refine all_of_verified_fourth_slice seedRow184_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow184).drop 6).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow184) = true
  refine all_of_verified_fourth_slice seedRow184_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow184).drop 10).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow184) = true
  refine all_of_verified_fourth_slice seedRow184_part3 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow184).drop 19).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow184) = true
  decide +kernel

theorem firstFarther_suffix_slice_039 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 180).take 5).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow180_checked
  · exact seedRow181_checked
  · exact seedRow182_checked
  · exact seedRow183_checked
  · exact seedRow184_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
