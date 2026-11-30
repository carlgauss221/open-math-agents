import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow151 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨151, by decide +kernel⟩

private theorem seedRow151_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow151 = true := by
  decide +kernel

private def seedRow152 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨152, by decide +kernel⟩

private theorem seedRow152_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow152 = true := by
  decide +kernel

private def seedRow153 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨153, by decide +kernel⟩

private theorem seedRow153_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow153 = true := by
  decide +kernel

private def seedRow154 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨154, by decide +kernel⟩

private theorem seedRow154_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow154 = true := by
  decide +kernel

private def seedRow155 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨155, by decide +kernel⟩

private theorem seedRow155_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow155 = true := by
  decide +kernel

private def seedRow156 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨156, by decide +kernel⟩

private theorem seedRow156_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow156).drop 0).take 6).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow156) = true := by
  decide +kernel

private theorem seedRow156_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow156).drop 6).take 9).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow156) = true := by
  decide +kernel

private theorem seedRow156_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow156).drop 15).take 2).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow156) = true := by
  decide +kernel

private theorem seedRow156_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow156 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow156).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow156) = true
  refine all_of_verified_fourth_slice seedRow156_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow156).drop 6).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow156) = true
  refine all_of_verified_fourth_slice seedRow156_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow156).drop 15).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow156) = true
  refine all_of_verified_fourth_slice seedRow156_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow156).drop 17).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow156) = true
  decide +kernel

private def seedRow157 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨157, by decide +kernel⟩

private theorem seedRow157_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow157).drop 0).take 5).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow157) = true := by
  decide +kernel

private theorem seedRow157_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow157).drop 5).take 8).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow157) = true := by
  decide +kernel

private theorem seedRow157_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow157).drop 13).take 6).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow157) = true := by
  decide +kernel

private theorem seedRow157_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow157 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow157).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow157) = true
  refine all_of_verified_fourth_slice seedRow157_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow157).drop 5).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow157) = true
  refine all_of_verified_fourth_slice seedRow157_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow157).drop 13).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow157) = true
  refine all_of_verified_fourth_slice seedRow157_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow157).drop 19).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow157) = true
  decide +kernel

theorem firstFarther_suffix_slice_031 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 151).take 7).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow151_checked
  · exact seedRow152_checked
  · exact seedRow153_checked
  · exact seedRow154_checked
  · exact seedRow155_checked
  · exact seedRow156_checked
  · exact seedRow157_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
