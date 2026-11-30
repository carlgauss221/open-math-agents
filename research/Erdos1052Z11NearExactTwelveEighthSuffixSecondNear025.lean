import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head274 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨274, by decide +kernel⟩

private theorem head_checked274 : eighthHeadCheck 57541523968855453 25364273089539473407 head274 = true := by
  decide +kernel

private def head275 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨275, by decide +kernel⟩

private theorem head_checked275 : eighthHeadCheck 57541523968855453 25364273089539473407 head275 = true := by
  decide +kernel

private def head276 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨276, by decide +kernel⟩

private theorem head_checked276 : eighthHeadCheck 57541523968855453 25364273089539473407 head276 = true := by
  decide +kernel

private def head277 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨277, by decide +kernel⟩

private theorem head_checked277 : eighthHeadCheck 57541523968855453 25364273089539473407 head277 = true := by
  decide +kernel

private def head278 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨278, by decide +kernel⟩

private theorem head_checked278 : eighthHeadCheck 57541523968855453 25364273089539473407 head278 = true := by
  decide +kernel

private def head279 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨279, by decide +kernel⟩

private theorem head_checked279 : eighthHeadCheck 57541523968855453 25364273089539473407 head279 = true := by
  decide +kernel

private def head280 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨280, by decide +kernel⟩

private theorem head_checked280 : eighthHeadCheck 57541523968855453 25364273089539473407 head280 = true := by
  decide +kernel

private def head281 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨281, by decide +kernel⟩

private theorem head_checked281 : eighthHeadCheck 57541523968855453 25364273089539473407 head281 = true := by
  decide +kernel

private def head282 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨282, by decide +kernel⟩

private theorem head_checked282 : eighthHeadCheck 57541523968855453 25364273089539473407 head282 = true := by
  decide +kernel

private def head283 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨283, by decide +kernel⟩

private theorem head_checked283 : eighthHeadCheck 57541523968855453 25364273089539473407 head283 = true := by
  decide +kernel

private def head284 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨284, by decide +kernel⟩

private theorem head_checked284 : eighthHeadCheck 57541523968855453 25364273089539473407 head284 = true := by
  decide +kernel

private def head285 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨285, by decide +kernel⟩

private theorem head_checked285 : eighthHeadCheck 57541523968855453 25364273089539473407 head285 = true := by
  decide +kernel

private def head286 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨286, by decide +kernel⟩

private theorem head_checked286 : eighthHeadCheck 57541523968855453 25364273089539473407 head286 = true := by
  decide +kernel

private def head287 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨287, by decide +kernel⟩

private theorem head_checked287 : eighthHeadCheck 57541523968855453 25364273089539473407 head287 = true := by
  decide +kernel

theorem secondNear_suffix_slice_025 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 274).take 14).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked274
  · exact head_checked275
  · exact head_checked276
  · exact head_checked277
  · exact head_checked278
  · exact head_checked279
  · exact head_checked280
  · exact head_checked281
  · exact head_checked282
  · exact head_checked283
  · exact head_checked284
  · exact head_checked285
  · exact head_checked286
  · exact head_checked287

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
