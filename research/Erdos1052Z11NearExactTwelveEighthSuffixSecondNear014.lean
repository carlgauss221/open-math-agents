import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head141 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨141, by decide +kernel⟩

private theorem head_checked141 : eighthHeadCheck 57541523968855453 25364273089539473407 head141 = true := by
  decide +kernel

private def head142 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨142, by decide +kernel⟩

private theorem head_checked142 : eighthHeadCheck 57541523968855453 25364273089539473407 head142 = true := by
  decide +kernel

private def head143 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨143, by decide +kernel⟩

private theorem head_checked143 : eighthHeadCheck 57541523968855453 25364273089539473407 head143 = true := by
  decide +kernel

private def head144 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨144, by decide +kernel⟩

private theorem head_checked144 : eighthHeadCheck 57541523968855453 25364273089539473407 head144 = true := by
  decide +kernel

private def head145 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨145, by decide +kernel⟩

private theorem head_checked145 : eighthHeadCheck 57541523968855453 25364273089539473407 head145 = true := by
  decide +kernel

private def head146 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨146, by decide +kernel⟩

private theorem head_checked146 : eighthHeadCheck 57541523968855453 25364273089539473407 head146 = true := by
  decide +kernel

private def head147 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨147, by decide +kernel⟩

private theorem head_checked147 : eighthHeadCheck 57541523968855453 25364273089539473407 head147 = true := by
  decide +kernel

private def head148 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨148, by decide +kernel⟩

private theorem head_checked148 : eighthHeadCheck 57541523968855453 25364273089539473407 head148 = true := by
  decide +kernel

private def head149 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨149, by decide +kernel⟩

private theorem head_checked149 : eighthHeadCheck 57541523968855453 25364273089539473407 head149 = true := by
  decide +kernel

private def head150 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨150, by decide +kernel⟩

private theorem head_checked150 : eighthHeadCheck 57541523968855453 25364273089539473407 head150 = true := by
  decide +kernel

private def head151 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨151, by decide +kernel⟩

private theorem head_checked151 : eighthHeadCheck 57541523968855453 25364273089539473407 head151 = true := by
  decide +kernel

private def head152 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨152, by decide +kernel⟩

private theorem head_checked152 : eighthHeadCheck 57541523968855453 25364273089539473407 head152 = true := by
  decide +kernel

private def head153 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨153, by decide +kernel⟩

private theorem head_checked153 : eighthHeadCheck 57541523968855453 25364273089539473407 head153 = true := by
  decide +kernel

private def head154 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨154, by decide +kernel⟩

private theorem head_checked154 : eighthHeadCheck 57541523968855453 25364273089539473407 head154 = true := by
  decide +kernel

private def head155 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨155, by decide +kernel⟩

private theorem head_checked155 : eighthHeadCheck 57541523968855453 25364273089539473407 head155 = true := by
  decide +kernel

private def head156 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨156, by decide +kernel⟩

private theorem head_checked156 : eighthHeadCheck 57541523968855453 25364273089539473407 head156 = true := by
  decide +kernel

private def head157 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨157, by decide +kernel⟩

private theorem head_checked157 : eighthHeadCheck 57541523968855453 25364273089539473407 head157 = true := by
  decide +kernel

theorem secondNear_suffix_slice_014 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 141).take 17).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked141
  · exact head_checked142
  · exact head_checked143
  · exact head_checked144
  · exact head_checked145
  · exact head_checked146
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

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
