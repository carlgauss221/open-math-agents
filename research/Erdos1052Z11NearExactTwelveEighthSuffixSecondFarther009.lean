import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head107 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨107, by decide +kernel⟩

private theorem head_checked107 : eighthHeadCheck 57541523968855453 40509232342592651263 head107 = true := by
  decide +kernel

private def head108 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨108, by decide +kernel⟩

private theorem head_checked108 : eighthHeadCheck 57541523968855453 40509232342592651263 head108 = true := by
  decide +kernel

private def head109 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨109, by decide +kernel⟩

private theorem head_checked109 : eighthHeadCheck 57541523968855453 40509232342592651263 head109 = true := by
  decide +kernel

private def head110 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨110, by decide +kernel⟩

private theorem head_checked110 : eighthHeadCheck 57541523968855453 40509232342592651263 head110 = true := by
  decide +kernel

private def head111 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨111, by decide +kernel⟩

private theorem head_checked111 : eighthHeadCheck 57541523968855453 40509232342592651263 head111 = true := by
  decide +kernel

private def head112 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨112, by decide +kernel⟩

private theorem head_checked112 : eighthHeadCheck 57541523968855453 40509232342592651263 head112 = true := by
  decide +kernel

private def head113 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨113, by decide +kernel⟩

private theorem head_checked113 : eighthHeadCheck 57541523968855453 40509232342592651263 head113 = true := by
  decide +kernel

private def head114 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨114, by decide +kernel⟩

private theorem head_checked114 : eighthHeadCheck 57541523968855453 40509232342592651263 head114 = true := by
  decide +kernel

private def head115 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨115, by decide +kernel⟩

private theorem head_checked115 : eighthHeadCheck 57541523968855453 40509232342592651263 head115 = true := by
  decide +kernel

private def head116 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨116, by decide +kernel⟩

private theorem head_checked116 : eighthHeadCheck 57541523968855453 40509232342592651263 head116 = true := by
  decide +kernel

private def head117 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨117, by decide +kernel⟩

private theorem head_checked117 : eighthHeadCheck 57541523968855453 40509232342592651263 head117 = true := by
  decide +kernel

private def head118 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨118, by decide +kernel⟩

private theorem head_checked118 : eighthHeadCheck 57541523968855453 40509232342592651263 head118 = true := by
  decide +kernel

private def head119 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨119, by decide +kernel⟩

private theorem head_checked119 : eighthHeadCheck 57541523968855453 40509232342592651263 head119 = true := by
  decide +kernel

private def head120 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨120, by decide +kernel⟩

private theorem head_checked120 : eighthHeadCheck 57541523968855453 40509232342592651263 head120 = true := by
  decide +kernel

private def head121 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨121, by decide +kernel⟩

private theorem head_checked121 : eighthHeadCheck 57541523968855453 40509232342592651263 head121 = true := by
  decide +kernel

private def head122 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨122, by decide +kernel⟩

private theorem head_checked122 : eighthHeadCheck 57541523968855453 40509232342592651263 head122 = true := by
  decide +kernel

private def head123 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨123, by decide +kernel⟩

private theorem head_checked123 : eighthHeadCheck 57541523968855453 40509232342592651263 head123 = true := by
  decide +kernel

private def head124 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨124, by decide +kernel⟩

private theorem head_checked124 : eighthHeadCheck 57541523968855453 40509232342592651263 head124 = true := by
  decide +kernel

private def head125 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨125, by decide +kernel⟩

private theorem head_checked125 : eighthHeadCheck 57541523968855453 40509232342592651263 head125 = true := by
  decide +kernel

theorem secondFarther_suffix_slice_009 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 107).take 19).all (eighthHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked107
  · exact head_checked108
  · exact head_checked109
  · exact head_checked110
  · exact head_checked111
  · exact head_checked112
  · exact head_checked113
  · exact head_checked114
  · exact head_checked115
  · exact head_checked116
  · exact head_checked117
  · exact head_checked118
  · exact head_checked119
  · exact head_checked120
  · exact head_checked121
  · exact head_checked122
  · exact head_checked123
  · exact head_checked124
  · exact head_checked125

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
