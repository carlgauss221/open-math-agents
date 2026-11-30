import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head157 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨157, by decide +kernel⟩

private theorem head_checked157 : eighthHeadCheck 57541523965341613 40509232342592651263 head157 = true := by
  decide +kernel

private def head158 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨158, by decide +kernel⟩

private theorem head_checked158 : eighthHeadCheck 57541523965341613 40509232342592651263 head158 = true := by
  decide +kernel

private def head159 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨159, by decide +kernel⟩

private theorem head_checked159 : eighthHeadCheck 57541523965341613 40509232342592651263 head159 = true := by
  decide +kernel

private def head160 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨160, by decide +kernel⟩

private theorem head_checked160 : eighthHeadCheck 57541523965341613 40509232342592651263 head160 = true := by
  decide +kernel

private def head161 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨161, by decide +kernel⟩

private theorem head_checked161 : eighthHeadCheck 57541523965341613 40509232342592651263 head161 = true := by
  decide +kernel

private def head162 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨162, by decide +kernel⟩

private theorem head_checked162 : eighthHeadCheck 57541523965341613 40509232342592651263 head162 = true := by
  decide +kernel

private def head163 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨163, by decide +kernel⟩

private theorem head_checked163 : eighthHeadCheck 57541523965341613 40509232342592651263 head163 = true := by
  decide +kernel

private def head164 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨164, by decide +kernel⟩

private theorem head_checked164 : eighthHeadCheck 57541523965341613 40509232342592651263 head164 = true := by
  decide +kernel

private def head165 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨165, by decide +kernel⟩

private theorem head_checked165 : eighthHeadCheck 57541523965341613 40509232342592651263 head165 = true := by
  decide +kernel

theorem firstFarther_suffix_slice_016 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 157).take 9).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked157
  · exact head_checked158
  · exact head_checked159
  · exact head_checked160
  · exact head_checked161
  · exact head_checked162
  · exact head_checked163
  · exact head_checked164
  · exact head_checked165

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
