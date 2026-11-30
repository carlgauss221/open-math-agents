import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head122 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨122, by decide +kernel⟩

private theorem head_checked122 : eighthHeadCheck 57541523968855453 25364273089539473407 head122 = true := by
  decide +kernel

private def head123 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨123, by decide +kernel⟩

private theorem head_checked123 : eighthHeadCheck 57541523968855453 25364273089539473407 head123 = true := by
  decide +kernel

private def head124 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨124, by decide +kernel⟩

private theorem head_checked124 : eighthHeadCheck 57541523968855453 25364273089539473407 head124 = true := by
  decide +kernel

private def head125 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨125, by decide +kernel⟩

private theorem head_checked125 : eighthHeadCheck 57541523968855453 25364273089539473407 head125 = true := by
  decide +kernel

private def head126 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨126, by decide +kernel⟩

private theorem head_checked126 : eighthHeadCheck 57541523968855453 25364273089539473407 head126 = true := by
  decide +kernel

private def head127 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨127, by decide +kernel⟩

private theorem head_checked127 : eighthHeadCheck 57541523968855453 25364273089539473407 head127 = true := by
  decide +kernel

private def head128 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨128, by decide +kernel⟩

private theorem head_checked128 : eighthHeadCheck 57541523968855453 25364273089539473407 head128 = true := by
  decide +kernel

private def head129 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨129, by decide +kernel⟩

private theorem head_checked129 : eighthHeadCheck 57541523968855453 25364273089539473407 head129 = true := by
  decide +kernel

private def head130 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨130, by decide +kernel⟩

private theorem head_checked130 : eighthHeadCheck 57541523968855453 25364273089539473407 head130 = true := by
  decide +kernel

private def head131 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨131, by decide +kernel⟩

private theorem head_checked131 : eighthHeadCheck 57541523968855453 25364273089539473407 head131 = true := by
  decide +kernel

private def head132 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨132, by decide +kernel⟩

private theorem head_checked132 : eighthHeadCheck 57541523968855453 25364273089539473407 head132 = true := by
  decide +kernel

theorem secondNear_suffix_slice_012 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 122).take 11).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked122
  · exact head_checked123
  · exact head_checked124
  · exact head_checked125
  · exact head_checked126
  · exact head_checked127
  · exact head_checked128
  · exact head_checked129
  · exact head_checked130
  · exact head_checked131
  · exact head_checked132

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
