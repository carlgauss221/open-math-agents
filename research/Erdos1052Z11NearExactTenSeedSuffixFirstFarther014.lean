import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow75 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨75, by decide +kernel⟩

private theorem seedRow75_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow75).drop 0).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow75) = true := by
  decide +kernel

private theorem seedRow75_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow75).drop 3).take 4).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow75) = true := by
  decide +kernel

private theorem seedRow75_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow75).drop 7).take 9).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow75) = true := by
  decide +kernel

private theorem seedRow75_part3 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow75).drop 16).take 1).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow75) = true := by
  decide +kernel

private theorem seedRow75_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow75 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow75).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow75) = true
  refine all_of_verified_fourth_slice seedRow75_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow75).drop 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow75) = true
  refine all_of_verified_fourth_slice seedRow75_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow75).drop 7).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow75) = true
  refine all_of_verified_fourth_slice seedRow75_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow75).drop 16).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow75) = true
  refine all_of_verified_fourth_slice seedRow75_part3 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow75).drop 17).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow75) = true
  decide +kernel

private def seedRow76 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨76, by decide +kernel⟩

private theorem seedRow76_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow76).drop 0).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow76) = true := by
  decide +kernel

private theorem seedRow76_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow76).drop 3).take 5).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow76) = true := by
  decide +kernel

private theorem seedRow76_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow76).drop 8).take 7).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow76) = true := by
  decide +kernel

private theorem seedRow76_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow76 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow76).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow76) = true
  refine all_of_verified_fourth_slice seedRow76_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow76).drop 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow76) = true
  refine all_of_verified_fourth_slice seedRow76_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow76).drop 8).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow76) = true
  refine all_of_verified_fourth_slice seedRow76_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow76).drop 15).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow76) = true
  decide +kernel

theorem firstFarther_suffix_slice_014 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 75).take 2).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow75_checked
  · exact seedRow76_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
