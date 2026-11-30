import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head42 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨42, by decide +kernel⟩

private theorem head_checked42 : eighthHeadCheck 57541523968855453 25364273089539473407 head42 = true := by
  decide +kernel

private def head43 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨43, by decide +kernel⟩

private theorem head_checked43 : eighthHeadCheck 57541523968855453 25364273089539473407 head43 = true := by
  decide +kernel

private def head44 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨44, by decide +kernel⟩

private theorem head_checked44 : eighthHeadCheck 57541523968855453 25364273089539473407 head44 = true := by
  decide +kernel

private def head45 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨45, by decide +kernel⟩

private theorem head_checked45 : eighthHeadCheck 57541523968855453 25364273089539473407 head45 = true := by
  decide +kernel

private def head46 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨46, by decide +kernel⟩

private theorem head_checked46 : eighthHeadCheck 57541523968855453 25364273089539473407 head46 = true := by
  decide +kernel

private def head47 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨47, by decide +kernel⟩

private theorem head_checked47 : eighthHeadCheck 57541523968855453 25364273089539473407 head47 = true := by
  decide +kernel

private def head48 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨48, by decide +kernel⟩

private theorem head_checked48 : eighthHeadCheck 57541523968855453 25364273089539473407 head48 = true := by
  decide +kernel

private def head49 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨49, by decide +kernel⟩

private theorem head_checked49 : eighthHeadCheck 57541523968855453 25364273089539473407 head49 = true := by
  decide +kernel

private def head50 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨50, by decide +kernel⟩

private theorem head_checked50 : eighthHeadCheck 57541523968855453 25364273089539473407 head50 = true := by
  decide +kernel

private def head51 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨51, by decide +kernel⟩

private theorem head_checked51 : eighthHeadCheck 57541523968855453 25364273089539473407 head51 = true := by
  decide +kernel

theorem secondNear_suffix_slice_004 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 42).take 10).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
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

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
