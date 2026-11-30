import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow54 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨54, by decide +kernel⟩

private theorem seedRow54_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow54 = true := by
  decide +kernel

private def seedRow55 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨55, by decide +kernel⟩

private theorem seedRow55_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow55 = true := by
  decide +kernel

private def seedRow56 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨56, by decide +kernel⟩

private theorem seedRow56_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow56 = true := by
  decide +kernel

private def seedRow57 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨57, by decide +kernel⟩

private theorem seedRow57_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow57 = true := by
  decide +kernel

private def seedRow58 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨58, by decide +kernel⟩

private theorem seedRow58_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow58 = true := by
  decide +kernel

private def seedRow59 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨59, by decide +kernel⟩

private theorem seedRow59_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow59 = true := by
  decide +kernel

private def seedRow60 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨60, by decide +kernel⟩

private theorem seedRow60_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow60 = true := by
  decide +kernel

private def seedRow61 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨61, by decide +kernel⟩

private theorem seedRow61_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow61 = true := by
  decide +kernel

private def seedRow62 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨62, by decide +kernel⟩

private theorem seedRow62_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow62 = true := by
  decide +kernel

private def seedRow63 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨63, by decide +kernel⟩

private theorem seedRow63_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow63 = true := by
  decide +kernel

private def seedRow64 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨64, by decide +kernel⟩

private theorem seedRow64_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow64).drop 0).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow64) = true := by
  decide +kernel

private theorem seedRow64_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow64).drop 3).take 7).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow64) = true := by
  decide +kernel

private theorem seedRow64_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow64).drop 10).take 6).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow64) = true := by
  decide +kernel

private theorem seedRow64_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow64 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow64).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow64) = true
  refine all_of_verified_fourth_slice seedRow64_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow64).drop 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow64) = true
  refine all_of_verified_fourth_slice seedRow64_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow64).drop 10).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow64) = true
  refine all_of_verified_fourth_slice seedRow64_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow64).drop 16).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow64) = true
  decide +kernel

theorem firstFarther_suffix_slice_011 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 54).take 11).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow54_checked
  · exact seedRow55_checked
  · exact seedRow56_checked
  · exact seedRow57_checked
  · exact seedRow58_checked
  · exact seedRow59_checked
  · exact seedRow60_checked
  · exact seedRow61_checked
  · exact seedRow62_checked
  · exact seedRow63_checked
  · exact seedRow64_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
