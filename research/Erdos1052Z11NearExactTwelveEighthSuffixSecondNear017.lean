import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head186 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨186, by decide +kernel⟩

private theorem head_checked186 : eighthHeadCheck 57541523968855453 25364273089539473407 head186 = true := by
  decide +kernel

private def head187 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨187, by decide +kernel⟩

private theorem head_checked187 : eighthHeadCheck 57541523968855453 25364273089539473407 head187 = true := by
  decide +kernel

private def head188 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨188, by decide +kernel⟩

private theorem head_checked188 : eighthHeadCheck 57541523968855453 25364273089539473407 head188 = true := by
  decide +kernel

private def head189 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨189, by decide +kernel⟩

private theorem head_checked189 : eighthHeadCheck 57541523968855453 25364273089539473407 head189 = true := by
  decide +kernel

private def head190 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨190, by decide +kernel⟩

private theorem head_checked190 : eighthHeadCheck 57541523968855453 25364273089539473407 head190 = true := by
  decide +kernel

private def head191 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨191, by decide +kernel⟩

private theorem head_checked191 : eighthHeadCheck 57541523968855453 25364273089539473407 head191 = true := by
  decide +kernel

private def head192 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨192, by decide +kernel⟩

private theorem head_checked192 : eighthHeadCheck 57541523968855453 25364273089539473407 head192 = true := by
  decide +kernel

private def head193 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨193, by decide +kernel⟩

private theorem head_checked193 : eighthHeadCheck 57541523968855453 25364273089539473407 head193 = true := by
  decide +kernel

private def head194 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨194, by decide +kernel⟩

private theorem head_checked194 : eighthHeadCheck 57541523968855453 25364273089539473407 head194 = true := by
  decide +kernel

private def head195 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨195, by decide +kernel⟩

private theorem head_checked195 : eighthHeadCheck 57541523968855453 25364273089539473407 head195 = true := by
  decide +kernel

private def head196 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨196, by decide +kernel⟩

private theorem head_checked196 : eighthHeadCheck 57541523968855453 25364273089539473407 head196 = true := by
  decide +kernel

private def head197 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨197, by decide +kernel⟩

private theorem head_checked197 : eighthHeadCheck 57541523968855453 25364273089539473407 head197 = true := by
  decide +kernel

private def head198 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨198, by decide +kernel⟩

private theorem head_checked198 : eighthHeadCheck 57541523968855453 25364273089539473407 head198 = true := by
  decide +kernel

private def head199 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨199, by decide +kernel⟩

private theorem head_checked199 : eighthHeadCheck 57541523968855453 25364273089539473407 head199 = true := by
  decide +kernel

private def head200 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨200, by decide +kernel⟩

private theorem head_checked200 : eighthHeadCheck 57541523968855453 25364273089539473407 head200 = true := by
  decide +kernel

private def head201 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨201, by decide +kernel⟩

private theorem head_checked201 : eighthHeadCheck 57541523968855453 25364273089539473407 head201 = true := by
  decide +kernel

private def head202 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨202, by decide +kernel⟩

private theorem head_checked202 : eighthHeadCheck 57541523968855453 25364273089539473407 head202 = true := by
  decide +kernel

private def head203 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨203, by decide +kernel⟩

private theorem head_checked203 : eighthHeadCheck 57541523968855453 25364273089539473407 head203 = true := by
  decide +kernel

private def head204 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨204, by decide +kernel⟩

private theorem head_checked204 : eighthHeadCheck 57541523968855453 25364273089539473407 head204 = true := by
  decide +kernel

theorem secondNear_suffix_slice_017 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 186).take 19).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked186
  · exact head_checked187
  · exact head_checked188
  · exact head_checked189
  · exact head_checked190
  · exact head_checked191
  · exact head_checked192
  · exact head_checked193
  · exact head_checked194
  · exact head_checked195
  · exact head_checked196
  · exact head_checked197
  · exact head_checked198
  · exact head_checked199
  · exact head_checked200
  · exact head_checked201
  · exact head_checked202
  · exact head_checked203
  · exact head_checked204

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
