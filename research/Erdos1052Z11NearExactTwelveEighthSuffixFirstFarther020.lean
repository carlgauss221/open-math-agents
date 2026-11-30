import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head185 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨185, by decide +kernel⟩

private theorem head_185_part_0 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head185).drop 0).take 5).all (eighthFourthCheck 57541523965341613 40509232342592651263 head185) = true := by
  decide +kernel

private theorem head_185_part_1 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head185).drop 5).take 4).all (eighthFourthCheck 57541523965341613 40509232342592651263 head185) = true := by
  decide +kernel

private theorem head_185_part_2 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head185).drop 9).take 4).all (eighthFourthCheck 57541523965341613 40509232342592651263 head185) = true := by
  decide +kernel

private theorem head_checked185 : eighthHeadCheck 57541523965341613 40509232342592651263 head185 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head185).drop 0).all (eighthFourthCheck 57541523965341613 40509232342592651263 head185) = true
  refine all_of_verified_fourth_slice head_185_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head185).drop 5).all (eighthFourthCheck 57541523965341613 40509232342592651263 head185) = true
  refine all_of_verified_fourth_slice head_185_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head185).drop 9).all (eighthFourthCheck 57541523965341613 40509232342592651263 head185) = true
  refine all_of_verified_fourth_slice head_185_part_2 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head185).drop 13).all (eighthFourthCheck 57541523965341613 40509232342592651263 head185) = true
  decide +kernel

private def head186 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨186, by decide +kernel⟩

private theorem head_186_part_0 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head186).drop 0).take 5).all (eighthFourthCheck 57541523965341613 40509232342592651263 head186) = true := by
  decide +kernel

private theorem head_186_part_1 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head186).drop 5).take 4).all (eighthFourthCheck 57541523965341613 40509232342592651263 head186) = true := by
  decide +kernel

private theorem head_186_part_2 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head186).drop 9).take 3).all (eighthFourthCheck 57541523965341613 40509232342592651263 head186) = true := by
  decide +kernel

private theorem head_checked186 : eighthHeadCheck 57541523965341613 40509232342592651263 head186 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head186).drop 0).all (eighthFourthCheck 57541523965341613 40509232342592651263 head186) = true
  refine all_of_verified_fourth_slice head_186_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head186).drop 5).all (eighthFourthCheck 57541523965341613 40509232342592651263 head186) = true
  refine all_of_verified_fourth_slice head_186_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head186).drop 9).all (eighthFourthCheck 57541523965341613 40509232342592651263 head186) = true
  refine all_of_verified_fourth_slice head_186_part_2 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head186).drop 12).all (eighthFourthCheck 57541523965341613 40509232342592651263 head186) = true
  decide +kernel

private def head187 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨187, by decide +kernel⟩

private theorem head_187_part_0 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head187).drop 0).take 3).all (eighthFourthCheck 57541523965341613 40509232342592651263 head187) = true := by
  decide +kernel

private theorem head_187_part_1 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head187).drop 3).take 2).all (eighthFourthCheck 57541523965341613 40509232342592651263 head187) = true := by
  decide +kernel

private theorem head_187_part_2 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head187).drop 5).take 5).all (eighthFourthCheck 57541523965341613 40509232342592651263 head187) = true := by
  decide +kernel

private theorem head_checked187 : eighthHeadCheck 57541523965341613 40509232342592651263 head187 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head187).drop 0).all (eighthFourthCheck 57541523965341613 40509232342592651263 head187) = true
  refine all_of_verified_fourth_slice head_187_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head187).drop 3).all (eighthFourthCheck 57541523965341613 40509232342592651263 head187) = true
  refine all_of_verified_fourth_slice head_187_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head187).drop 5).all (eighthFourthCheck 57541523965341613 40509232342592651263 head187) = true
  refine all_of_verified_fourth_slice head_187_part_2 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head187).drop 10).all (eighthFourthCheck 57541523965341613 40509232342592651263 head187) = true
  decide +kernel

theorem firstFarther_suffix_slice_020 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 185).take 3).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked185
  · exact head_checked186
  · exact head_checked187

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
