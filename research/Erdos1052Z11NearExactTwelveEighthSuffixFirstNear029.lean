import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head260 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨260, by decide +kernel⟩

private theorem head_checked260 : eighthHeadCheck 57541523965341613 25364273089539473407 head260 = true := by
  decide +kernel

private def head261 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨261, by decide +kernel⟩

private theorem head_checked261 : eighthHeadCheck 57541523965341613 25364273089539473407 head261 = true := by
  decide +kernel

private def head262 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨262, by decide +kernel⟩

private theorem head_checked262 : eighthHeadCheck 57541523965341613 25364273089539473407 head262 = true := by
  decide +kernel

private def head263 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨263, by decide +kernel⟩

private theorem head_checked263 : eighthHeadCheck 57541523965341613 25364273089539473407 head263 = true := by
  decide +kernel

private def head264 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨264, by decide +kernel⟩

private theorem head_checked264 : eighthHeadCheck 57541523965341613 25364273089539473407 head264 = true := by
  decide +kernel

private def head265 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨265, by decide +kernel⟩

private theorem head_checked265 : eighthHeadCheck 57541523965341613 25364273089539473407 head265 = true := by
  decide +kernel

private def head266 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨266, by decide +kernel⟩

private theorem head_checked266 : eighthHeadCheck 57541523965341613 25364273089539473407 head266 = true := by
  decide +kernel

private def head267 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨267, by decide +kernel⟩

private theorem head_checked267 : eighthHeadCheck 57541523965341613 25364273089539473407 head267 = true := by
  decide +kernel

private def head268 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨268, by decide +kernel⟩

private theorem head_checked268 : eighthHeadCheck 57541523965341613 25364273089539473407 head268 = true := by
  decide +kernel

private def head269 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨269, by decide +kernel⟩

private theorem head_checked269 : eighthHeadCheck 57541523965341613 25364273089539473407 head269 = true := by
  decide +kernel

private def head270 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨270, by decide +kernel⟩

private theorem head_checked270 : eighthHeadCheck 57541523965341613 25364273089539473407 head270 = true := by
  decide +kernel

private def head271 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨271, by decide +kernel⟩

private theorem head_checked271 : eighthHeadCheck 57541523965341613 25364273089539473407 head271 = true := by
  decide +kernel

private def head272 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨272, by decide +kernel⟩

private theorem head_checked272 : eighthHeadCheck 57541523965341613 25364273089539473407 head272 = true := by
  decide +kernel

private def head273 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨273, by decide +kernel⟩

private theorem head_checked273 : eighthHeadCheck 57541523965341613 25364273089539473407 head273 = true := by
  decide +kernel

private def head274 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨274, by decide +kernel⟩

private theorem head_checked274 : eighthHeadCheck 57541523965341613 25364273089539473407 head274 = true := by
  decide +kernel

private def head275 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨275, by decide +kernel⟩

private theorem head_checked275 : eighthHeadCheck 57541523965341613 25364273089539473407 head275 = true := by
  decide +kernel

private def head276 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨276, by decide +kernel⟩

private theorem head_checked276 : eighthHeadCheck 57541523965341613 25364273089539473407 head276 = true := by
  decide +kernel

private def head277 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨277, by decide +kernel⟩

private theorem head_checked277 : eighthHeadCheck 57541523965341613 25364273089539473407 head277 = true := by
  decide +kernel

private def head278 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨278, by decide +kernel⟩

private theorem head_checked278 : eighthHeadCheck 57541523965341613 25364273089539473407 head278 = true := by
  decide +kernel

private def head279 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨279, by decide +kernel⟩

private theorem head_checked279 : eighthHeadCheck 57541523965341613 25364273089539473407 head279 = true := by
  decide +kernel

theorem firstNear_suffix_slice_029 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 260).take 20).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked260
  · exact head_checked261
  · exact head_checked262
  · exact head_checked263
  · exact head_checked264
  · exact head_checked265
  · exact head_checked266
  · exact head_checked267
  · exact head_checked268
  · exact head_checked269
  · exact head_checked270
  · exact head_checked271
  · exact head_checked272
  · exact head_checked273
  · exact head_checked274
  · exact head_checked275
  · exact head_checked276
  · exact head_checked277
  · exact head_checked278
  · exact head_checked279

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
