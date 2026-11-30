import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head174 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨174, by decide +kernel⟩

private theorem head_174_part_0 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head174).drop 0).take 6).all (eighthFourthCheck 57541523965341613 40509232342592651263 head174) = true := by
  decide +kernel

private theorem head_174_part_1 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head174).drop 6).take 7).all (eighthFourthCheck 57541523965341613 40509232342592651263 head174) = true := by
  decide +kernel

private theorem head_174_part_2 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head174).drop 13).take 2).all (eighthFourthCheck 57541523965341613 40509232342592651263 head174) = true := by
  decide +kernel

private theorem head_checked174 : eighthHeadCheck 57541523965341613 40509232342592651263 head174 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head174).drop 0).all (eighthFourthCheck 57541523965341613 40509232342592651263 head174) = true
  refine all_of_verified_fourth_slice head_174_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head174).drop 6).all (eighthFourthCheck 57541523965341613 40509232342592651263 head174) = true
  refine all_of_verified_fourth_slice head_174_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head174).drop 13).all (eighthFourthCheck 57541523965341613 40509232342592651263 head174) = true
  refine all_of_verified_fourth_slice head_174_part_2 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head174).drop 15).all (eighthFourthCheck 57541523965341613 40509232342592651263 head174) = true
  decide +kernel

private def head175 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨175, by decide +kernel⟩

private theorem head_175_part_0 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head175).drop 0).take 6).all (eighthFourthCheck 57541523965341613 40509232342592651263 head175) = true := by
  decide +kernel

private theorem head_175_part_1 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head175).drop 6).take 9).all (eighthFourthCheck 57541523965341613 40509232342592651263 head175) = true := by
  decide +kernel

private theorem head_checked175 : eighthHeadCheck 57541523965341613 40509232342592651263 head175 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head175).drop 0).all (eighthFourthCheck 57541523965341613 40509232342592651263 head175) = true
  refine all_of_verified_fourth_slice head_175_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head175).drop 6).all (eighthFourthCheck 57541523965341613 40509232342592651263 head175) = true
  refine all_of_verified_fourth_slice head_175_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head175).drop 15).all (eighthFourthCheck 57541523965341613 40509232342592651263 head175) = true
  decide +kernel

private def head176 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨176, by decide +kernel⟩

private theorem head_checked176 : eighthHeadCheck 57541523965341613 40509232342592651263 head176 = true := by
  decide +kernel

private def head177 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨177, by decide +kernel⟩

private theorem head_177_part_0 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head177).drop 0).take 4).all (eighthFourthCheck 57541523965341613 40509232342592651263 head177) = true := by
  decide +kernel

private theorem head_177_part_1 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head177).drop 4).take 7).all (eighthFourthCheck 57541523965341613 40509232342592651263 head177) = true := by
  decide +kernel

private theorem head_177_part_2 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head177).drop 11).take 2).all (eighthFourthCheck 57541523965341613 40509232342592651263 head177) = true := by
  decide +kernel

private theorem head_checked177 : eighthHeadCheck 57541523965341613 40509232342592651263 head177 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head177).drop 0).all (eighthFourthCheck 57541523965341613 40509232342592651263 head177) = true
  refine all_of_verified_fourth_slice head_177_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head177).drop 4).all (eighthFourthCheck 57541523965341613 40509232342592651263 head177) = true
  refine all_of_verified_fourth_slice head_177_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head177).drop 11).all (eighthFourthCheck 57541523965341613 40509232342592651263 head177) = true
  refine all_of_verified_fourth_slice head_177_part_2 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head177).drop 13).all (eighthFourthCheck 57541523965341613 40509232342592651263 head177) = true
  decide +kernel

theorem firstFarther_suffix_slice_018 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 174).take 4).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked174
  · exact head_checked175
  · exact head_checked176
  · exact head_checked177

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
