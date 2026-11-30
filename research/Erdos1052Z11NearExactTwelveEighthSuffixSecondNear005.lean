import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head52 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨52, by decide +kernel⟩

private theorem head_checked52 : eighthHeadCheck 57541523968855453 25364273089539473407 head52 = true := by
  decide +kernel

private def head53 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨53, by decide +kernel⟩

private theorem head_checked53 : eighthHeadCheck 57541523968855453 25364273089539473407 head53 = true := by
  decide +kernel

private def head54 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨54, by decide +kernel⟩

private theorem head_checked54 : eighthHeadCheck 57541523968855453 25364273089539473407 head54 = true := by
  decide +kernel

private def head55 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨55, by decide +kernel⟩

private theorem head_checked55 : eighthHeadCheck 57541523968855453 25364273089539473407 head55 = true := by
  decide +kernel

private def head56 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨56, by decide +kernel⟩

private theorem head_checked56 : eighthHeadCheck 57541523968855453 25364273089539473407 head56 = true := by
  decide +kernel

private def head57 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨57, by decide +kernel⟩

private theorem head_checked57 : eighthHeadCheck 57541523968855453 25364273089539473407 head57 = true := by
  decide +kernel

private def head58 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨58, by decide +kernel⟩

private theorem head_checked58 : eighthHeadCheck 57541523968855453 25364273089539473407 head58 = true := by
  decide +kernel

private def head59 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨59, by decide +kernel⟩

private theorem head_checked59 : eighthHeadCheck 57541523968855453 25364273089539473407 head59 = true := by
  decide +kernel

private def head60 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨60, by decide +kernel⟩

private theorem head_checked60 : eighthHeadCheck 57541523968855453 25364273089539473407 head60 = true := by
  decide +kernel

private def head61 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨61, by decide +kernel⟩

private theorem head_checked61 : eighthHeadCheck 57541523968855453 25364273089539473407 head61 = true := by
  decide +kernel

private def head62 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨62, by decide +kernel⟩

private theorem head_checked62 : eighthHeadCheck 57541523968855453 25364273089539473407 head62 = true := by
  decide +kernel

private def head63 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨63, by decide +kernel⟩

private theorem head_checked63 : eighthHeadCheck 57541523968855453 25364273089539473407 head63 = true := by
  decide +kernel

theorem secondNear_suffix_slice_005 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 52).take 12).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked52
  · exact head_checked53
  · exact head_checked54
  · exact head_checked55
  · exact head_checked56
  · exact head_checked57
  · exact head_checked58
  · exact head_checked59
  · exact head_checked60
  · exact head_checked61
  · exact head_checked62
  · exact head_checked63

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
