import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head241 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨241, by decide +kernel⟩

private theorem head_checked241 : eighthHeadCheck 57541523965341613 40509232342592651263 head241 = true := by
  decide +kernel

private def head242 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨242, by decide +kernel⟩

private theorem head_checked242 : eighthHeadCheck 57541523965341613 40509232342592651263 head242 = true := by
  decide +kernel

private def head243 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨243, by decide +kernel⟩

private theorem head_checked243 : eighthHeadCheck 57541523965341613 40509232342592651263 head243 = true := by
  decide +kernel

private def head244 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨244, by decide +kernel⟩

private theorem head_checked244 : eighthHeadCheck 57541523965341613 40509232342592651263 head244 = true := by
  decide +kernel

private def head245 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨245, by decide +kernel⟩

private theorem head_checked245 : eighthHeadCheck 57541523965341613 40509232342592651263 head245 = true := by
  decide +kernel

private def head246 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨246, by decide +kernel⟩

private theorem head_checked246 : eighthHeadCheck 57541523965341613 40509232342592651263 head246 = true := by
  decide +kernel

private def head247 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨247, by decide +kernel⟩

private theorem head_checked247 : eighthHeadCheck 57541523965341613 40509232342592651263 head247 = true := by
  decide +kernel

private def head248 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨248, by decide +kernel⟩

private theorem head_checked248 : eighthHeadCheck 57541523965341613 40509232342592651263 head248 = true := by
  decide +kernel

private def head249 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨249, by decide +kernel⟩

private theorem head_checked249 : eighthHeadCheck 57541523965341613 40509232342592651263 head249 = true := by
  decide +kernel

private def head250 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨250, by decide +kernel⟩

private theorem head_checked250 : eighthHeadCheck 57541523965341613 40509232342592651263 head250 = true := by
  decide +kernel

private def head251 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨251, by decide +kernel⟩

private theorem head_checked251 : eighthHeadCheck 57541523965341613 40509232342592651263 head251 = true := by
  decide +kernel

private def head252 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨252, by decide +kernel⟩

private theorem head_checked252 : eighthHeadCheck 57541523965341613 40509232342592651263 head252 = true := by
  decide +kernel

private def head253 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨253, by decide +kernel⟩

private theorem head_checked253 : eighthHeadCheck 57541523965341613 40509232342592651263 head253 = true := by
  decide +kernel

private def head254 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨254, by decide +kernel⟩

private theorem head_254_part_0 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head254).drop 0).take 3).all (eighthFourthCheck 57541523965341613 40509232342592651263 head254) = true := by
  decide +kernel

private theorem head_254_part_1 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head254).drop 3).take 4).all (eighthFourthCheck 57541523965341613 40509232342592651263 head254) = true := by
  decide +kernel

private theorem head_254_part_2 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head254).drop 7).take 7).all (eighthFourthCheck 57541523965341613 40509232342592651263 head254) = true := by
  decide +kernel

private theorem head_254_part_3 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head254).drop 14).take 1).all (eighthFourthCheck 57541523965341613 40509232342592651263 head254) = true := by
  decide +kernel

private theorem head_checked254 : eighthHeadCheck 57541523965341613 40509232342592651263 head254 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head254).drop 0).all (eighthFourthCheck 57541523965341613 40509232342592651263 head254) = true
  refine all_of_verified_fourth_slice head_254_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head254).drop 3).all (eighthFourthCheck 57541523965341613 40509232342592651263 head254) = true
  refine all_of_verified_fourth_slice head_254_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head254).drop 7).all (eighthFourthCheck 57541523965341613 40509232342592651263 head254) = true
  refine all_of_verified_fourth_slice head_254_part_2 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head254).drop 14).all (eighthFourthCheck 57541523965341613 40509232342592651263 head254) = true
  refine all_of_verified_fourth_slice head_254_part_3 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head254).drop 15).all (eighthFourthCheck 57541523965341613 40509232342592651263 head254) = true
  decide +kernel

theorem firstFarther_suffix_slice_026 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 241).take 14).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked241
  · exact head_checked242
  · exact head_checked243
  · exact head_checked244
  · exact head_checked245
  · exact head_checked246
  · exact head_checked247
  · exact head_checked248
  · exact head_checked249
  · exact head_checked250
  · exact head_checked251
  · exact head_checked252
  · exact head_checked253
  · exact head_checked254

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
