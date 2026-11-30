import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head163 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨163, by decide +kernel⟩

private theorem head_checked163 : eighthHeadCheck 57541523968855453 40509232342592651263 head163 = true := by
  decide +kernel

private def head164 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨164, by decide +kernel⟩

private theorem head_checked164 : eighthHeadCheck 57541523968855453 40509232342592651263 head164 = true := by
  decide +kernel

private def head165 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨165, by decide +kernel⟩

private theorem head_checked165 : eighthHeadCheck 57541523968855453 40509232342592651263 head165 = true := by
  decide +kernel

private def head166 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨166, by decide +kernel⟩

private theorem head_checked166 : eighthHeadCheck 57541523968855453 40509232342592651263 head166 = true := by
  decide +kernel

private def head167 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨167, by decide +kernel⟩

private theorem head_checked167 : eighthHeadCheck 57541523968855453 40509232342592651263 head167 = true := by
  decide +kernel

private def head168 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨168, by decide +kernel⟩

private theorem head_checked168 : eighthHeadCheck 57541523968855453 40509232342592651263 head168 = true := by
  decide +kernel

private def head169 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨169, by decide +kernel⟩

private theorem head_checked169 : eighthHeadCheck 57541523968855453 40509232342592651263 head169 = true := by
  decide +kernel

private def head170 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨170, by decide +kernel⟩

private theorem head_checked170 : eighthHeadCheck 57541523968855453 40509232342592651263 head170 = true := by
  decide +kernel

private def head171 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨171, by decide +kernel⟩

private theorem head_checked171 : eighthHeadCheck 57541523968855453 40509232342592651263 head171 = true := by
  decide +kernel

private def head172 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨172, by decide +kernel⟩

private theorem head_checked172 : eighthHeadCheck 57541523968855453 40509232342592651263 head172 = true := by
  decide +kernel

theorem secondFarther_suffix_slice_014 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 163).take 10).all (eighthHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked163
  · exact head_checked164
  · exact head_checked165
  · exact head_checked166
  · exact head_checked167
  · exact head_checked168
  · exact head_checked169
  · exact head_checked170
  · exact head_checked171
  · exact head_checked172

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
