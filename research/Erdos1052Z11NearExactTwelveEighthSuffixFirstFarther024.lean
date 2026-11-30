import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head220 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨220, by decide +kernel⟩

private theorem head_checked220 : eighthHeadCheck 57541523965341613 40509232342592651263 head220 = true := by
  decide +kernel

private def head221 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨221, by decide +kernel⟩

private theorem head_checked221 : eighthHeadCheck 57541523965341613 40509232342592651263 head221 = true := by
  decide +kernel

private def head222 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨222, by decide +kernel⟩

private theorem head_checked222 : eighthHeadCheck 57541523965341613 40509232342592651263 head222 = true := by
  decide +kernel

private def head223 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨223, by decide +kernel⟩

private theorem head_checked223 : eighthHeadCheck 57541523965341613 40509232342592651263 head223 = true := by
  decide +kernel

private def head224 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨224, by decide +kernel⟩

private theorem head_checked224 : eighthHeadCheck 57541523965341613 40509232342592651263 head224 = true := by
  decide +kernel

private def head225 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨225, by decide +kernel⟩

private theorem head_checked225 : eighthHeadCheck 57541523965341613 40509232342592651263 head225 = true := by
  decide +kernel

private def head226 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨226, by decide +kernel⟩

private theorem head_226_part_0 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head226).drop 0).take 6).all (eighthFourthCheck 57541523965341613 40509232342592651263 head226) = true := by
  decide +kernel

private theorem head_226_part_1 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head226).drop 6).take 8).all (eighthFourthCheck 57541523965341613 40509232342592651263 head226) = true := by
  decide +kernel

private theorem head_checked226 : eighthHeadCheck 57541523965341613 40509232342592651263 head226 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head226).drop 0).all (eighthFourthCheck 57541523965341613 40509232342592651263 head226) = true
  refine all_of_verified_fourth_slice head_226_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head226).drop 6).all (eighthFourthCheck 57541523965341613 40509232342592651263 head226) = true
  refine all_of_verified_fourth_slice head_226_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head226).drop 14).all (eighthFourthCheck 57541523965341613 40509232342592651263 head226) = true
  decide +kernel

private def head227 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨227, by decide +kernel⟩

private theorem head_checked227 : eighthHeadCheck 57541523965341613 40509232342592651263 head227 = true := by
  decide +kernel

theorem firstFarther_suffix_slice_024 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 220).take 8).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked220
  · exact head_checked221
  · exact head_checked222
  · exact head_checked223
  · exact head_checked224
  · exact head_checked225
  · exact head_checked226
  · exact head_checked227

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
