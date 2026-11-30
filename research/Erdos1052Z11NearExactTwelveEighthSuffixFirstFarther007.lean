import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head77 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨77, by decide +kernel⟩

private theorem head_77_part_0 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head77).drop 0).take 4).all (eighthFourthCheck 57541523965341613 40509232342592651263 head77) = true := by
  decide +kernel

private theorem head_77_part_1 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head77).drop 4).take 8).all (eighthFourthCheck 57541523965341613 40509232342592651263 head77) = true := by
  decide +kernel

private theorem head_checked77 : eighthHeadCheck 57541523965341613 40509232342592651263 head77 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head77).drop 0).all (eighthFourthCheck 57541523965341613 40509232342592651263 head77) = true
  refine all_of_verified_fourth_slice head_77_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head77).drop 4).all (eighthFourthCheck 57541523965341613 40509232342592651263 head77) = true
  refine all_of_verified_fourth_slice head_77_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head77).drop 12).all (eighthFourthCheck 57541523965341613 40509232342592651263 head77) = true
  decide +kernel

private def head78 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨78, by decide +kernel⟩

private theorem head_checked78 : eighthHeadCheck 57541523965341613 40509232342592651263 head78 = true := by
  decide +kernel

private def head79 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨79, by decide +kernel⟩

private theorem head_checked79 : eighthHeadCheck 57541523965341613 40509232342592651263 head79 = true := by
  decide +kernel

private def head80 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨80, by decide +kernel⟩

private theorem head_checked80 : eighthHeadCheck 57541523965341613 40509232342592651263 head80 = true := by
  decide +kernel

private def head81 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨81, by decide +kernel⟩

private theorem head_checked81 : eighthHeadCheck 57541523965341613 40509232342592651263 head81 = true := by
  decide +kernel

private def head82 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨82, by decide +kernel⟩

private theorem head_checked82 : eighthHeadCheck 57541523965341613 40509232342592651263 head82 = true := by
  decide +kernel

private def head83 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨83, by decide +kernel⟩

private theorem head_checked83 : eighthHeadCheck 57541523965341613 40509232342592651263 head83 = true := by
  decide +kernel

private def head84 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨84, by decide +kernel⟩

private theorem head_84_part_0 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head84).drop 0).take 4).all (eighthFourthCheck 57541523965341613 40509232342592651263 head84) = true := by
  decide +kernel

private theorem head_84_part_1 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head84).drop 4).take 6).all (eighthFourthCheck 57541523965341613 40509232342592651263 head84) = true := by
  decide +kernel

private theorem head_84_part_2 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head84).drop 10).take 3).all (eighthFourthCheck 57541523965341613 40509232342592651263 head84) = true := by
  decide +kernel

private theorem head_checked84 : eighthHeadCheck 57541523965341613 40509232342592651263 head84 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head84).drop 0).all (eighthFourthCheck 57541523965341613 40509232342592651263 head84) = true
  refine all_of_verified_fourth_slice head_84_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head84).drop 4).all (eighthFourthCheck 57541523965341613 40509232342592651263 head84) = true
  refine all_of_verified_fourth_slice head_84_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head84).drop 10).all (eighthFourthCheck 57541523965341613 40509232342592651263 head84) = true
  refine all_of_verified_fourth_slice head_84_part_2 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head84).drop 13).all (eighthFourthCheck 57541523965341613 40509232342592651263 head84) = true
  decide +kernel

theorem firstFarther_suffix_slice_007 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 77).take 8).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked77
  · exact head_checked78
  · exact head_checked79
  · exact head_checked80
  · exact head_checked81
  · exact head_checked82
  · exact head_checked83
  · exact head_checked84

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
