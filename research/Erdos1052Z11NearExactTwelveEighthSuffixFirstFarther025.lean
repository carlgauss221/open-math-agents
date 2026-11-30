import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head228 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨228, by decide +kernel⟩

private theorem head_checked228 : eighthHeadCheck 57541523965341613 40509232342592651263 head228 = true := by
  decide +kernel

private def head229 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨229, by decide +kernel⟩

private theorem head_checked229 : eighthHeadCheck 57541523965341613 40509232342592651263 head229 = true := by
  decide +kernel

private def head230 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨230, by decide +kernel⟩

private theorem head_checked230 : eighthHeadCheck 57541523965341613 40509232342592651263 head230 = true := by
  decide +kernel

private def head231 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨231, by decide +kernel⟩

private theorem head_checked231 : eighthHeadCheck 57541523965341613 40509232342592651263 head231 = true := by
  decide +kernel

private def head232 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨232, by decide +kernel⟩

private theorem head_checked232 : eighthHeadCheck 57541523965341613 40509232342592651263 head232 = true := by
  decide +kernel

private def head233 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨233, by decide +kernel⟩

private theorem head_checked233 : eighthHeadCheck 57541523965341613 40509232342592651263 head233 = true := by
  decide +kernel

private def head234 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨234, by decide +kernel⟩

private theorem head_234_part_0 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head234).drop 0).take 4).all (eighthFourthCheck 57541523965341613 40509232342592651263 head234) = true := by
  decide +kernel

private theorem head_234_part_1 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head234).drop 4).take 6).all (eighthFourthCheck 57541523965341613 40509232342592651263 head234) = true := by
  decide +kernel

private theorem head_checked234 : eighthHeadCheck 57541523965341613 40509232342592651263 head234 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head234).drop 0).all (eighthFourthCheck 57541523965341613 40509232342592651263 head234) = true
  refine all_of_verified_fourth_slice head_234_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head234).drop 4).all (eighthFourthCheck 57541523965341613 40509232342592651263 head234) = true
  refine all_of_verified_fourth_slice head_234_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head234).drop 10).all (eighthFourthCheck 57541523965341613 40509232342592651263 head234) = true
  decide +kernel

private def head235 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨235, by decide +kernel⟩

private theorem head_checked235 : eighthHeadCheck 57541523965341613 40509232342592651263 head235 = true := by
  decide +kernel

private def head236 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨236, by decide +kernel⟩

private theorem head_checked236 : eighthHeadCheck 57541523965341613 40509232342592651263 head236 = true := by
  decide +kernel

private def head237 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨237, by decide +kernel⟩

private theorem head_checked237 : eighthHeadCheck 57541523965341613 40509232342592651263 head237 = true := by
  decide +kernel

private def head238 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨238, by decide +kernel⟩

private theorem head_checked238 : eighthHeadCheck 57541523965341613 40509232342592651263 head238 = true := by
  decide +kernel

private def head239 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨239, by decide +kernel⟩

private theorem head_checked239 : eighthHeadCheck 57541523965341613 40509232342592651263 head239 = true := by
  decide +kernel

private def head240 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨240, by decide +kernel⟩

private theorem head_checked240 : eighthHeadCheck 57541523965341613 40509232342592651263 head240 = true := by
  decide +kernel

theorem firstFarther_suffix_slice_025 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 228).take 13).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked228
  · exact head_checked229
  · exact head_checked230
  · exact head_checked231
  · exact head_checked232
  · exact head_checked233
  · exact head_checked234
  · exact head_checked235
  · exact head_checked236
  · exact head_checked237
  · exact head_checked238
  · exact head_checked239
  · exact head_checked240

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
