import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head206 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨206, by decide +kernel⟩

private theorem head_checked206 : eighthHeadCheck 57541523968855453 40509232342592651263 head206 = true := by
  decide +kernel

private def head207 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨207, by decide +kernel⟩

private theorem head_checked207 : eighthHeadCheck 57541523968855453 40509232342592651263 head207 = true := by
  decide +kernel

private def head208 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨208, by decide +kernel⟩

private theorem head_checked208 : eighthHeadCheck 57541523968855453 40509232342592651263 head208 = true := by
  decide +kernel

private def head209 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨209, by decide +kernel⟩

private theorem head_checked209 : eighthHeadCheck 57541523968855453 40509232342592651263 head209 = true := by
  decide +kernel

private def head210 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨210, by decide +kernel⟩

private theorem head_checked210 : eighthHeadCheck 57541523968855453 40509232342592651263 head210 = true := by
  decide +kernel

private def head211 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨211, by decide +kernel⟩

private theorem head_checked211 : eighthHeadCheck 57541523968855453 40509232342592651263 head211 = true := by
  decide +kernel

private def head212 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨212, by decide +kernel⟩

private theorem head_checked212 : eighthHeadCheck 57541523968855453 40509232342592651263 head212 = true := by
  decide +kernel

theorem secondFarther_suffix_slice_017 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 206).take 7).all (eighthHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked206
  · exact head_checked207
  · exact head_checked208
  · exact head_checked209
  · exact head_checked210
  · exact head_checked211
  · exact head_checked212

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
