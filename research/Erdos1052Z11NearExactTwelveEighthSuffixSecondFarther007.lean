import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head81 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨81, by decide +kernel⟩

private theorem head_checked81 : eighthHeadCheck 57541523968855453 40509232342592651263 head81 = true := by
  decide +kernel

private def head82 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨82, by decide +kernel⟩

private theorem head_checked82 : eighthHeadCheck 57541523968855453 40509232342592651263 head82 = true := by
  decide +kernel

private def head83 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨83, by decide +kernel⟩

private theorem head_checked83 : eighthHeadCheck 57541523968855453 40509232342592651263 head83 = true := by
  decide +kernel

private def head84 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨84, by decide +kernel⟩

private theorem head_checked84 : eighthHeadCheck 57541523968855453 40509232342592651263 head84 = true := by
  decide +kernel

private def head85 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨85, by decide +kernel⟩

private theorem head_checked85 : eighthHeadCheck 57541523968855453 40509232342592651263 head85 = true := by
  decide +kernel

private def head86 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨86, by decide +kernel⟩

private theorem head_checked86 : eighthHeadCheck 57541523968855453 40509232342592651263 head86 = true := by
  decide +kernel

private def head87 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨87, by decide +kernel⟩

private theorem head_checked87 : eighthHeadCheck 57541523968855453 40509232342592651263 head87 = true := by
  decide +kernel

private def head88 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨88, by decide +kernel⟩

private theorem head_checked88 : eighthHeadCheck 57541523968855453 40509232342592651263 head88 = true := by
  decide +kernel

private def head89 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨89, by decide +kernel⟩

private theorem head_checked89 : eighthHeadCheck 57541523968855453 40509232342592651263 head89 = true := by
  decide +kernel

private def head90 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨90, by decide +kernel⟩

private theorem head_checked90 : eighthHeadCheck 57541523968855453 40509232342592651263 head90 = true := by
  decide +kernel

private def head91 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨91, by decide +kernel⟩

private theorem head_checked91 : eighthHeadCheck 57541523968855453 40509232342592651263 head91 = true := by
  decide +kernel

private def head92 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨92, by decide +kernel⟩

private theorem head_checked92 : eighthHeadCheck 57541523968855453 40509232342592651263 head92 = true := by
  decide +kernel

private def head93 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨93, by decide +kernel⟩

private theorem head_checked93 : eighthHeadCheck 57541523968855453 40509232342592651263 head93 = true := by
  decide +kernel

private def head94 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨94, by decide +kernel⟩

private theorem head_checked94 : eighthHeadCheck 57541523968855453 40509232342592651263 head94 = true := by
  decide +kernel

private def head95 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨95, by decide +kernel⟩

private theorem head_checked95 : eighthHeadCheck 57541523968855453 40509232342592651263 head95 = true := by
  decide +kernel

theorem secondFarther_suffix_slice_007 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 81).take 15).all (eighthHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked81
  · exact head_checked82
  · exact head_checked83
  · exact head_checked84
  · exact head_checked85
  · exact head_checked86
  · exact head_checked87
  · exact head_checked88
  · exact head_checked89
  · exact head_checked90
  · exact head_checked91
  · exact head_checked92
  · exact head_checked93
  · exact head_checked94
  · exact head_checked95

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
