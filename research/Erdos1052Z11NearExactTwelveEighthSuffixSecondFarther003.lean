import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head37 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨37, by decide +kernel⟩

private theorem head_checked37 : eighthHeadCheck 57541523968855453 40509232342592651263 head37 = true := by
  decide +kernel

private def head38 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨38, by decide +kernel⟩

private theorem head_checked38 : eighthHeadCheck 57541523968855453 40509232342592651263 head38 = true := by
  decide +kernel

private def head39 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨39, by decide +kernel⟩

private theorem head_checked39 : eighthHeadCheck 57541523968855453 40509232342592651263 head39 = true := by
  decide +kernel

private def head40 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨40, by decide +kernel⟩

private theorem head_checked40 : eighthHeadCheck 57541523968855453 40509232342592651263 head40 = true := by
  decide +kernel

private def head41 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨41, by decide +kernel⟩

private theorem head_checked41 : eighthHeadCheck 57541523968855453 40509232342592651263 head41 = true := by
  decide +kernel

private def head42 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨42, by decide +kernel⟩

private theorem head_checked42 : eighthHeadCheck 57541523968855453 40509232342592651263 head42 = true := by
  decide +kernel

private def head43 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨43, by decide +kernel⟩

private theorem head_checked43 : eighthHeadCheck 57541523968855453 40509232342592651263 head43 = true := by
  decide +kernel

private def head44 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨44, by decide +kernel⟩

private theorem head_checked44 : eighthHeadCheck 57541523968855453 40509232342592651263 head44 = true := by
  decide +kernel

private def head45 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨45, by decide +kernel⟩

private theorem head_checked45 : eighthHeadCheck 57541523968855453 40509232342592651263 head45 = true := by
  decide +kernel

private def head46 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨46, by decide +kernel⟩

private theorem head_checked46 : eighthHeadCheck 57541523968855453 40509232342592651263 head46 = true := by
  decide +kernel

private def head47 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨47, by decide +kernel⟩

private theorem head_checked47 : eighthHeadCheck 57541523968855453 40509232342592651263 head47 = true := by
  decide +kernel

private def head48 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨48, by decide +kernel⟩

private theorem head_checked48 : eighthHeadCheck 57541523968855453 40509232342592651263 head48 = true := by
  decide +kernel

private def head49 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨49, by decide +kernel⟩

private theorem head_checked49 : eighthHeadCheck 57541523968855453 40509232342592651263 head49 = true := by
  decide +kernel

private def head50 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨50, by decide +kernel⟩

private theorem head_checked50 : eighthHeadCheck 57541523968855453 40509232342592651263 head50 = true := by
  decide +kernel

private def head51 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨51, by decide +kernel⟩

private theorem head_checked51 : eighthHeadCheck 57541523968855453 40509232342592651263 head51 = true := by
  decide +kernel

private def head52 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨52, by decide +kernel⟩

private theorem head_checked52 : eighthHeadCheck 57541523968855453 40509232342592651263 head52 = true := by
  decide +kernel

private def head53 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨53, by decide +kernel⟩

private theorem head_checked53 : eighthHeadCheck 57541523968855453 40509232342592651263 head53 = true := by
  decide +kernel

private def head54 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨54, by decide +kernel⟩

private theorem head_checked54 : eighthHeadCheck 57541523968855453 40509232342592651263 head54 = true := by
  decide +kernel

private def head55 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨55, by decide +kernel⟩

private theorem head_checked55 : eighthHeadCheck 57541523968855453 40509232342592651263 head55 = true := by
  decide +kernel

theorem secondFarther_suffix_slice_003 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 37).take 19).all (eighthHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked37
  · exact head_checked38
  · exact head_checked39
  · exact head_checked40
  · exact head_checked41
  · exact head_checked42
  · exact head_checked43
  · exact head_checked44
  · exact head_checked45
  · exact head_checked46
  · exact head_checked47
  · exact head_checked48
  · exact head_checked49
  · exact head_checked50
  · exact head_checked51
  · exact head_checked52
  · exact head_checked53
  · exact head_checked54
  · exact head_checked55

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
