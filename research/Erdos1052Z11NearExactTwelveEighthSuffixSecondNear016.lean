import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head169 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨169, by decide +kernel⟩

private theorem head_checked169 : eighthHeadCheck 57541523968855453 25364273089539473407 head169 = true := by
  decide +kernel

private def head170 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨170, by decide +kernel⟩

private theorem head_checked170 : eighthHeadCheck 57541523968855453 25364273089539473407 head170 = true := by
  decide +kernel

private def head171 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨171, by decide +kernel⟩

private theorem head_checked171 : eighthHeadCheck 57541523968855453 25364273089539473407 head171 = true := by
  decide +kernel

private def head172 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨172, by decide +kernel⟩

private theorem head_checked172 : eighthHeadCheck 57541523968855453 25364273089539473407 head172 = true := by
  decide +kernel

private def head173 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨173, by decide +kernel⟩

private theorem head_checked173 : eighthHeadCheck 57541523968855453 25364273089539473407 head173 = true := by
  decide +kernel

private def head174 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨174, by decide +kernel⟩

private theorem head_checked174 : eighthHeadCheck 57541523968855453 25364273089539473407 head174 = true := by
  decide +kernel

private def head175 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨175, by decide +kernel⟩

private theorem head_checked175 : eighthHeadCheck 57541523968855453 25364273089539473407 head175 = true := by
  decide +kernel

private def head176 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨176, by decide +kernel⟩

private theorem head_checked176 : eighthHeadCheck 57541523968855453 25364273089539473407 head176 = true := by
  decide +kernel

private def head177 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨177, by decide +kernel⟩

private theorem head_checked177 : eighthHeadCheck 57541523968855453 25364273089539473407 head177 = true := by
  decide +kernel

private def head178 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨178, by decide +kernel⟩

private theorem head_checked178 : eighthHeadCheck 57541523968855453 25364273089539473407 head178 = true := by
  decide +kernel

private def head179 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨179, by decide +kernel⟩

private theorem head_checked179 : eighthHeadCheck 57541523968855453 25364273089539473407 head179 = true := by
  decide +kernel

private def head180 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨180, by decide +kernel⟩

private theorem head_checked180 : eighthHeadCheck 57541523968855453 25364273089539473407 head180 = true := by
  decide +kernel

private def head181 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨181, by decide +kernel⟩

private theorem head_checked181 : eighthHeadCheck 57541523968855453 25364273089539473407 head181 = true := by
  decide +kernel

private def head182 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨182, by decide +kernel⟩

private theorem head_checked182 : eighthHeadCheck 57541523968855453 25364273089539473407 head182 = true := by
  decide +kernel

private def head183 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨183, by decide +kernel⟩

private theorem head_checked183 : eighthHeadCheck 57541523968855453 25364273089539473407 head183 = true := by
  decide +kernel

private def head184 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨184, by decide +kernel⟩

private theorem head_checked184 : eighthHeadCheck 57541523968855453 25364273089539473407 head184 = true := by
  decide +kernel

private def head185 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨185, by decide +kernel⟩

private theorem head_checked185 : eighthHeadCheck 57541523968855453 25364273089539473407 head185 = true := by
  decide +kernel

theorem secondNear_suffix_slice_016 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 169).take 17).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked169
  · exact head_checked170
  · exact head_checked171
  · exact head_checked172
  · exact head_checked173
  · exact head_checked174
  · exact head_checked175
  · exact head_checked176
  · exact head_checked177
  · exact head_checked178
  · exact head_checked179
  · exact head_checked180
  · exact head_checked181
  · exact head_checked182
  · exact head_checked183
  · exact head_checked184
  · exact head_checked185

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
