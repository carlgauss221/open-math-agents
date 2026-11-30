import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head89 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨89, by decide +kernel⟩

private theorem head_checked89 : eighthHeadCheck 57541523965341613 40509232342592651263 head89 = true := by
  decide +kernel

private def head90 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨90, by decide +kernel⟩

private theorem head_90_part_0 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head90).drop 0).take 4).all (eighthFourthCheck 57541523965341613 40509232342592651263 head90) = true := by
  decide +kernel

private theorem head_90_part_1 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head90).drop 4).take 4).all (eighthFourthCheck 57541523965341613 40509232342592651263 head90) = true := by
  decide +kernel

private theorem head_90_part_2 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head90).drop 8).take 4).all (eighthFourthCheck 57541523965341613 40509232342592651263 head90) = true := by
  decide +kernel

private theorem head_checked90 : eighthHeadCheck 57541523965341613 40509232342592651263 head90 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head90).drop 0).all (eighthFourthCheck 57541523965341613 40509232342592651263 head90) = true
  refine all_of_verified_fourth_slice head_90_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head90).drop 4).all (eighthFourthCheck 57541523965341613 40509232342592651263 head90) = true
  refine all_of_verified_fourth_slice head_90_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head90).drop 8).all (eighthFourthCheck 57541523965341613 40509232342592651263 head90) = true
  refine all_of_verified_fourth_slice head_90_part_2 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head90).drop 12).all (eighthFourthCheck 57541523965341613 40509232342592651263 head90) = true
  decide +kernel

private def head91 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨91, by decide +kernel⟩

private theorem head_checked91 : eighthHeadCheck 57541523965341613 40509232342592651263 head91 = true := by
  decide +kernel

private def head92 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨92, by decide +kernel⟩

private theorem head_checked92 : eighthHeadCheck 57541523965341613 40509232342592651263 head92 = true := by
  decide +kernel

private def head93 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨93, by decide +kernel⟩

private theorem head_checked93 : eighthHeadCheck 57541523965341613 40509232342592651263 head93 = true := by
  decide +kernel

private def head94 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨94, by decide +kernel⟩

private theorem head_checked94 : eighthHeadCheck 57541523965341613 40509232342592651263 head94 = true := by
  decide +kernel

private def head95 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨95, by decide +kernel⟩

private theorem head_checked95 : eighthHeadCheck 57541523965341613 40509232342592651263 head95 = true := by
  decide +kernel

private def head96 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨96, by decide +kernel⟩

private theorem head_checked96 : eighthHeadCheck 57541523965341613 40509232342592651263 head96 = true := by
  decide +kernel

theorem firstFarther_suffix_slice_009 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 89).take 8).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked89
  · exact head_checked90
  · exact head_checked91
  · exact head_checked92
  · exact head_checked93
  · exact head_checked94
  · exact head_checked95
  · exact head_checked96

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
