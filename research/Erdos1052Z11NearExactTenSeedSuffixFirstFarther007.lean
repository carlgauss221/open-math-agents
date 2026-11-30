import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow28 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨28, by decide +kernel⟩

private theorem seedRow28_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow28).drop 0).take 5).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow28) = true := by
  decide +kernel

private theorem seedRow28_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow28).drop 5).take 7).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow28) = true := by
  decide +kernel

private theorem seedRow28_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow28).drop 12).take 6).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow28) = true := by
  decide +kernel

private theorem seedRow28_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow28 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow28).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow28) = true
  refine all_of_verified_fourth_slice seedRow28_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow28).drop 5).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow28) = true
  refine all_of_verified_fourth_slice seedRow28_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow28).drop 12).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow28) = true
  refine all_of_verified_fourth_slice seedRow28_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow28).drop 18).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow28) = true
  decide +kernel

private def seedRow29 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨29, by decide +kernel⟩

private theorem seedRow29_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow29).drop 0).take 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow29) = true := by
  decide +kernel

private theorem seedRow29_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow29).drop 4).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow29) = true := by
  decide +kernel

private theorem seedRow29_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow29).drop 7).take 9).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow29) = true := by
  decide +kernel

private theorem seedRow29_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow29 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow29).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow29) = true
  refine all_of_verified_fourth_slice seedRow29_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow29).drop 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow29) = true
  refine all_of_verified_fourth_slice seedRow29_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow29).drop 7).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow29) = true
  refine all_of_verified_fourth_slice seedRow29_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow29).drop 16).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow29) = true
  decide +kernel

theorem firstFarther_suffix_slice_007 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 28).take 2).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow28_checked
  · exact seedRow29_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
