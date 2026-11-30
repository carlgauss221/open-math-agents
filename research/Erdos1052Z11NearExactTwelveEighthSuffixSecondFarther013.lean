import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head147 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨147, by decide +kernel⟩

private theorem head_147_part_0 :
    (((eighthFourthChoices 57541523968855453 40509232342592651263 head147).drop 0).take 5).all (eighthFourthCheck 57541523968855453 40509232342592651263 head147) = true := by
  decide +kernel

private theorem head_147_part_1 :
    (((eighthFourthChoices 57541523968855453 40509232342592651263 head147).drop 5).take 6).all (eighthFourthCheck 57541523968855453 40509232342592651263 head147) = true := by
  decide +kernel

private theorem head_checked147 : eighthHeadCheck 57541523968855453 40509232342592651263 head147 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head147).drop 0).all (eighthFourthCheck 57541523968855453 40509232342592651263 head147) = true
  refine all_of_verified_fourth_slice head_147_part_0 ?_
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head147).drop 5).all (eighthFourthCheck 57541523968855453 40509232342592651263 head147) = true
  refine all_of_verified_fourth_slice head_147_part_1 ?_
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head147).drop 11).all (eighthFourthCheck 57541523968855453 40509232342592651263 head147) = true
  decide +kernel

private def head148 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨148, by decide +kernel⟩

private theorem head_checked148 : eighthHeadCheck 57541523968855453 40509232342592651263 head148 = true := by
  decide +kernel

private def head149 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨149, by decide +kernel⟩

private theorem head_checked149 : eighthHeadCheck 57541523968855453 40509232342592651263 head149 = true := by
  decide +kernel

private def head150 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨150, by decide +kernel⟩

private theorem head_checked150 : eighthHeadCheck 57541523968855453 40509232342592651263 head150 = true := by
  decide +kernel

private def head151 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨151, by decide +kernel⟩

private theorem head_checked151 : eighthHeadCheck 57541523968855453 40509232342592651263 head151 = true := by
  decide +kernel

private def head152 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨152, by decide +kernel⟩

private theorem head_checked152 : eighthHeadCheck 57541523968855453 40509232342592651263 head152 = true := by
  decide +kernel

private def head153 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨153, by decide +kernel⟩

private theorem head_checked153 : eighthHeadCheck 57541523968855453 40509232342592651263 head153 = true := by
  decide +kernel

private def head154 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨154, by decide +kernel⟩

private theorem head_checked154 : eighthHeadCheck 57541523968855453 40509232342592651263 head154 = true := by
  decide +kernel

private def head155 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨155, by decide +kernel⟩

private theorem head_checked155 : eighthHeadCheck 57541523968855453 40509232342592651263 head155 = true := by
  decide +kernel

private def head156 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨156, by decide +kernel⟩

private theorem head_checked156 : eighthHeadCheck 57541523968855453 40509232342592651263 head156 = true := by
  decide +kernel

private def head157 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨157, by decide +kernel⟩

private theorem head_checked157 : eighthHeadCheck 57541523968855453 40509232342592651263 head157 = true := by
  decide +kernel

private def head158 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨158, by decide +kernel⟩

private theorem head_checked158 : eighthHeadCheck 57541523968855453 40509232342592651263 head158 = true := by
  decide +kernel

private def head159 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨159, by decide +kernel⟩

private theorem head_checked159 : eighthHeadCheck 57541523968855453 40509232342592651263 head159 = true := by
  decide +kernel

private def head160 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨160, by decide +kernel⟩

private theorem head_checked160 : eighthHeadCheck 57541523968855453 40509232342592651263 head160 = true := by
  decide +kernel

private def head161 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨161, by decide +kernel⟩

private theorem head_checked161 : eighthHeadCheck 57541523968855453 40509232342592651263 head161 = true := by
  decide +kernel

private def head162 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨162, by decide +kernel⟩

private theorem head_checked162 : eighthHeadCheck 57541523968855453 40509232342592651263 head162 = true := by
  decide +kernel

theorem secondFarther_suffix_slice_013 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 147).take 16).all (eighthHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked147
  · exact head_checked148
  · exact head_checked149
  · exact head_checked150
  · exact head_checked151
  · exact head_checked152
  · exact head_checked153
  · exact head_checked154
  · exact head_checked155
  · exact head_checked156
  · exact head_checked157
  · exact head_checked158
  · exact head_checked159
  · exact head_checked160
  · exact head_checked161
  · exact head_checked162

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
