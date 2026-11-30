import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head14 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨14, by decide +kernel⟩

private theorem head_checked14 : eighthHeadCheck 57541523968855453 40509232342592651263 head14 = true := by
  decide +kernel

private def head15 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨15, by decide +kernel⟩

private theorem head_checked15 : eighthHeadCheck 57541523968855453 40509232342592651263 head15 = true := by
  decide +kernel

private def head16 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨16, by decide +kernel⟩

private theorem head_checked16 : eighthHeadCheck 57541523968855453 40509232342592651263 head16 = true := by
  decide +kernel

private def head17 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨17, by decide +kernel⟩

private theorem head_checked17 : eighthHeadCheck 57541523968855453 40509232342592651263 head17 = true := by
  decide +kernel

private def head18 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨18, by decide +kernel⟩

private theorem head_checked18 : eighthHeadCheck 57541523968855453 40509232342592651263 head18 = true := by
  decide +kernel

private def head19 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨19, by decide +kernel⟩

private theorem head_checked19 : eighthHeadCheck 57541523968855453 40509232342592651263 head19 = true := by
  decide +kernel

private def head20 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨20, by decide +kernel⟩

private theorem head_checked20 : eighthHeadCheck 57541523968855453 40509232342592651263 head20 = true := by
  decide +kernel

private def head21 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨21, by decide +kernel⟩

private theorem head_checked21 : eighthHeadCheck 57541523968855453 40509232342592651263 head21 = true := by
  decide +kernel

theorem secondFarther_suffix_slice_001 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 14).take 8).all (eighthHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked14
  · exact head_checked15
  · exact head_checked16
  · exact head_checked17
  · exact head_checked18
  · exact head_checked19
  · exact head_checked20
  · exact head_checked21

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
