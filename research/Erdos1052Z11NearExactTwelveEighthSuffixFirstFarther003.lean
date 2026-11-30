import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head28 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨28, by decide +kernel⟩

private theorem head_checked28 : eighthHeadCheck 57541523965341613 40509232342592651263 head28 = true := by
  decide +kernel

private def head29 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨29, by decide +kernel⟩

private theorem head_29_part_0 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head29).drop 0).take 6).all (eighthFourthCheck 57541523965341613 40509232342592651263 head29) = true := by
  decide +kernel

private theorem head_29_part_1 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head29).drop 6).take 9).all (eighthFourthCheck 57541523965341613 40509232342592651263 head29) = true := by
  decide +kernel

private theorem head_checked29 : eighthHeadCheck 57541523965341613 40509232342592651263 head29 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head29).drop 0).all (eighthFourthCheck 57541523965341613 40509232342592651263 head29) = true
  refine all_of_verified_fourth_slice head_29_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head29).drop 6).all (eighthFourthCheck 57541523965341613 40509232342592651263 head29) = true
  refine all_of_verified_fourth_slice head_29_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head29).drop 15).all (eighthFourthCheck 57541523965341613 40509232342592651263 head29) = true
  decide +kernel

private def head30 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨30, by decide +kernel⟩

private theorem head_checked30 : eighthHeadCheck 57541523965341613 40509232342592651263 head30 = true := by
  decide +kernel

private def head31 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨31, by decide +kernel⟩

private theorem head_checked31 : eighthHeadCheck 57541523965341613 40509232342592651263 head31 = true := by
  decide +kernel

private def head32 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨32, by decide +kernel⟩

private theorem head_checked32 : eighthHeadCheck 57541523965341613 40509232342592651263 head32 = true := by
  decide +kernel

private def head33 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨33, by decide +kernel⟩

private theorem head_checked33 : eighthHeadCheck 57541523965341613 40509232342592651263 head33 = true := by
  decide +kernel

private def head34 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨34, by decide +kernel⟩

private theorem head_checked34 : eighthHeadCheck 57541523965341613 40509232342592651263 head34 = true := by
  decide +kernel

private def head35 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨35, by decide +kernel⟩

private theorem head_checked35 : eighthHeadCheck 57541523965341613 40509232342592651263 head35 = true := by
  decide +kernel

private def head36 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨36, by decide +kernel⟩

private theorem head_checked36 : eighthHeadCheck 57541523965341613 40509232342592651263 head36 = true := by
  decide +kernel

private def head37 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨37, by decide +kernel⟩

private theorem head_checked37 : eighthHeadCheck 57541523965341613 40509232342592651263 head37 = true := by
  decide +kernel

private def head38 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨38, by decide +kernel⟩

private theorem head_checked38 : eighthHeadCheck 57541523965341613 40509232342592651263 head38 = true := by
  decide +kernel

theorem firstFarther_suffix_slice_003 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 28).take 11).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked28
  · exact head_checked29
  · exact head_checked30
  · exact head_checked31
  · exact head_checked32
  · exact head_checked33
  · exact head_checked34
  · exact head_checked35
  · exact head_checked36
  · exact head_checked37
  · exact head_checked38

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
