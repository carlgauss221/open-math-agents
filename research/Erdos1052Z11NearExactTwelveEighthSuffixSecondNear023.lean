import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head251 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨251, by decide +kernel⟩

private theorem head_checked251 : eighthHeadCheck 57541523968855453 25364273089539473407 head251 = true := by
  decide +kernel

private def head252 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨252, by decide +kernel⟩

private theorem head_checked252 : eighthHeadCheck 57541523968855453 25364273089539473407 head252 = true := by
  decide +kernel

private def head253 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨253, by decide +kernel⟩

private theorem head_checked253 : eighthHeadCheck 57541523968855453 25364273089539473407 head253 = true := by
  decide +kernel

private def head254 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨254, by decide +kernel⟩

private theorem head_checked254 : eighthHeadCheck 57541523968855453 25364273089539473407 head254 = true := by
  decide +kernel

private def head255 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨255, by decide +kernel⟩

private theorem head_checked255 : eighthHeadCheck 57541523968855453 25364273089539473407 head255 = true := by
  decide +kernel

private def head256 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨256, by decide +kernel⟩

private theorem head_checked256 : eighthHeadCheck 57541523968855453 25364273089539473407 head256 = true := by
  decide +kernel

private def head257 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨257, by decide +kernel⟩

private theorem head_checked257 : eighthHeadCheck 57541523968855453 25364273089539473407 head257 = true := by
  decide +kernel

private def head258 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨258, by decide +kernel⟩

private theorem head_checked258 : eighthHeadCheck 57541523968855453 25364273089539473407 head258 = true := by
  decide +kernel

private def head259 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨259, by decide +kernel⟩

private theorem head_checked259 : eighthHeadCheck 57541523968855453 25364273089539473407 head259 = true := by
  decide +kernel

private def head260 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨260, by decide +kernel⟩

private theorem head_checked260 : eighthHeadCheck 57541523968855453 25364273089539473407 head260 = true := by
  decide +kernel

private def head261 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨261, by decide +kernel⟩

private theorem head_checked261 : eighthHeadCheck 57541523968855453 25364273089539473407 head261 = true := by
  decide +kernel

theorem secondNear_suffix_slice_023 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 251).take 11).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked251
  · exact head_checked252
  · exact head_checked253
  · exact head_checked254
  · exact head_checked255
  · exact head_checked256
  · exact head_checked257
  · exact head_checked258
  · exact head_checked259
  · exact head_checked260
  · exact head_checked261

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
