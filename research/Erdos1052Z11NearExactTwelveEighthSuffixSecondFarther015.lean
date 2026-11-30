import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head173 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨173, by decide +kernel⟩

private theorem head_checked173 : eighthHeadCheck 57541523968855453 40509232342592651263 head173 = true := by
  decide +kernel

private def head174 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨174, by decide +kernel⟩

private theorem head_checked174 : eighthHeadCheck 57541523968855453 40509232342592651263 head174 = true := by
  decide +kernel

private def head175 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨175, by decide +kernel⟩

private theorem head_checked175 : eighthHeadCheck 57541523968855453 40509232342592651263 head175 = true := by
  decide +kernel

private def head176 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨176, by decide +kernel⟩

private theorem head_checked176 : eighthHeadCheck 57541523968855453 40509232342592651263 head176 = true := by
  decide +kernel

private def head177 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨177, by decide +kernel⟩

private theorem head_checked177 : eighthHeadCheck 57541523968855453 40509232342592651263 head177 = true := by
  decide +kernel

private def head178 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨178, by decide +kernel⟩

private theorem head_checked178 : eighthHeadCheck 57541523968855453 40509232342592651263 head178 = true := by
  decide +kernel

private def head179 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨179, by decide +kernel⟩

private theorem head_checked179 : eighthHeadCheck 57541523968855453 40509232342592651263 head179 = true := by
  decide +kernel

private def head180 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨180, by decide +kernel⟩

private theorem head_checked180 : eighthHeadCheck 57541523968855453 40509232342592651263 head180 = true := by
  decide +kernel

private def head181 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨181, by decide +kernel⟩

private theorem head_checked181 : eighthHeadCheck 57541523968855453 40509232342592651263 head181 = true := by
  decide +kernel

private def head182 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨182, by decide +kernel⟩

private theorem head_checked182 : eighthHeadCheck 57541523968855453 40509232342592651263 head182 = true := by
  decide +kernel

private def head183 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨183, by decide +kernel⟩

private theorem head_checked183 : eighthHeadCheck 57541523968855453 40509232342592651263 head183 = true := by
  decide +kernel

private def head184 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨184, by decide +kernel⟩

private theorem head_checked184 : eighthHeadCheck 57541523968855453 40509232342592651263 head184 = true := by
  decide +kernel

private def head185 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨185, by decide +kernel⟩

private theorem head_checked185 : eighthHeadCheck 57541523968855453 40509232342592651263 head185 = true := by
  decide +kernel

private def head186 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨186, by decide +kernel⟩

private theorem head_checked186 : eighthHeadCheck 57541523968855453 40509232342592651263 head186 = true := by
  decide +kernel

private def head187 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨187, by decide +kernel⟩

private theorem head_checked187 : eighthHeadCheck 57541523968855453 40509232342592651263 head187 = true := by
  decide +kernel

private def head188 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨188, by decide +kernel⟩

private theorem head_checked188 : eighthHeadCheck 57541523968855453 40509232342592651263 head188 = true := by
  decide +kernel

private def head189 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨189, by decide +kernel⟩

private theorem head_checked189 : eighthHeadCheck 57541523968855453 40509232342592651263 head189 = true := by
  decide +kernel

private def head190 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨190, by decide +kernel⟩

private theorem head_checked190 : eighthHeadCheck 57541523968855453 40509232342592651263 head190 = true := by
  decide +kernel

theorem secondFarther_suffix_slice_015 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 173).take 18).all (eighthHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked173
  · exact head_checked174
  · exact head_checked175
  · exact head_checked176
  · exact head_checked177
  · exact head_checked178
  · exact head_checked179
  · exact head_checked180
  · exact head_checked181
  · exact head_checked182
  · exact head_checked183
  · exact head_checked184
  · exact head_checked185
  · exact head_checked186
  · exact head_checked187
  · exact head_checked188
  · exact head_checked189
  · exact head_checked190

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
