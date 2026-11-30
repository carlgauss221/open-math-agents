import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head19 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨19, by decide +kernel⟩

private theorem head_checked19 : eighthHeadCheck 57541523965341613 40509232342592651263 head19 = true := by
  decide +kernel

private def head20 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨20, by decide +kernel⟩

private theorem head_20_part_0 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head20).drop 0).take 6).all (eighthFourthCheck 57541523965341613 40509232342592651263 head20) = true := by
  decide +kernel

private theorem head_20_part_1 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head20).drop 6).take 9).all (eighthFourthCheck 57541523965341613 40509232342592651263 head20) = true := by
  decide +kernel

private theorem head_checked20 : eighthHeadCheck 57541523965341613 40509232342592651263 head20 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head20).drop 0).all (eighthFourthCheck 57541523965341613 40509232342592651263 head20) = true
  refine all_of_verified_fourth_slice head_20_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head20).drop 6).all (eighthFourthCheck 57541523965341613 40509232342592651263 head20) = true
  refine all_of_verified_fourth_slice head_20_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head20).drop 15).all (eighthFourthCheck 57541523965341613 40509232342592651263 head20) = true
  decide +kernel

private def head21 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨21, by decide +kernel⟩

private theorem head_checked21 : eighthHeadCheck 57541523965341613 40509232342592651263 head21 = true := by
  decide +kernel

private def head22 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨22, by decide +kernel⟩

private theorem head_checked22 : eighthHeadCheck 57541523965341613 40509232342592651263 head22 = true := by
  decide +kernel

private def head23 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨23, by decide +kernel⟩

private theorem head_checked23 : eighthHeadCheck 57541523965341613 40509232342592651263 head23 = true := by
  decide +kernel

private def head24 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨24, by decide +kernel⟩

private theorem head_checked24 : eighthHeadCheck 57541523965341613 40509232342592651263 head24 = true := by
  decide +kernel

private def head25 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨25, by decide +kernel⟩

private theorem head_checked25 : eighthHeadCheck 57541523965341613 40509232342592651263 head25 = true := by
  decide +kernel

private def head26 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨26, by decide +kernel⟩

private theorem head_checked26 : eighthHeadCheck 57541523965341613 40509232342592651263 head26 = true := by
  decide +kernel

private def head27 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨27, by decide +kernel⟩

private theorem head_checked27 : eighthHeadCheck 57541523965341613 40509232342592651263 head27 = true := by
  decide +kernel

theorem firstFarther_suffix_slice_002 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 19).take 9).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked19
  · exact head_checked20
  · exact head_checked21
  · exact head_checked22
  · exact head_checked23
  · exact head_checked24
  · exact head_checked25
  · exact head_checked26
  · exact head_checked27

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
