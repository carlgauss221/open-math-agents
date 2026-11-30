import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head288 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨288, by decide +kernel⟩

private theorem head_checked288 : eighthHeadCheck 57541523968855453 25364273089539473407 head288 = true := by
  decide +kernel

private def head289 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨289, by decide +kernel⟩

private theorem head_checked289 : eighthHeadCheck 57541523968855453 25364273089539473407 head289 = true := by
  decide +kernel

private def head290 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨290, by decide +kernel⟩

private theorem head_checked290 : eighthHeadCheck 57541523968855453 25364273089539473407 head290 = true := by
  decide +kernel

private def head291 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨291, by decide +kernel⟩

private theorem head_checked291 : eighthHeadCheck 57541523968855453 25364273089539473407 head291 = true := by
  decide +kernel

private def head292 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨292, by decide +kernel⟩

private theorem head_checked292 : eighthHeadCheck 57541523968855453 25364273089539473407 head292 = true := by
  decide +kernel

private def head293 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨293, by decide +kernel⟩

private theorem head_checked293 : eighthHeadCheck 57541523968855453 25364273089539473407 head293 = true := by
  decide +kernel

private def head294 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨294, by decide +kernel⟩

private theorem head_checked294 : eighthHeadCheck 57541523968855453 25364273089539473407 head294 = true := by
  decide +kernel

private def head295 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨295, by decide +kernel⟩

private theorem head_checked295 : eighthHeadCheck 57541523968855453 25364273089539473407 head295 = true := by
  decide +kernel

private def head296 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨296, by decide +kernel⟩

private theorem head_checked296 : eighthHeadCheck 57541523968855453 25364273089539473407 head296 = true := by
  decide +kernel

private def head297 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨297, by decide +kernel⟩

private theorem head_checked297 : eighthHeadCheck 57541523968855453 25364273089539473407 head297 = true := by
  decide +kernel

private def head298 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨298, by decide +kernel⟩

private theorem head_checked298 : eighthHeadCheck 57541523968855453 25364273089539473407 head298 = true := by
  decide +kernel

private def head299 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨299, by decide +kernel⟩

private theorem head_checked299 : eighthHeadCheck 57541523968855453 25364273089539473407 head299 = true := by
  decide +kernel

private def head300 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨300, by decide +kernel⟩

private theorem head_checked300 : eighthHeadCheck 57541523968855453 25364273089539473407 head300 = true := by
  decide +kernel

private def head301 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨301, by decide +kernel⟩

private theorem head_checked301 : eighthHeadCheck 57541523968855453 25364273089539473407 head301 = true := by
  decide +kernel

private def head302 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨302, by decide +kernel⟩

private theorem head_checked302 : eighthHeadCheck 57541523968855453 25364273089539473407 head302 = true := by
  decide +kernel

private def head303 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨303, by decide +kernel⟩

private theorem head_checked303 : eighthHeadCheck 57541523968855453 25364273089539473407 head303 = true := by
  decide +kernel

theorem secondNear_suffix_slice_026 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 288).take 16).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked288
  · exact head_checked289
  · exact head_checked290
  · exact head_checked291
  · exact head_checked292
  · exact head_checked293
  · exact head_checked294
  · exact head_checked295
  · exact head_checked296
  · exact head_checked297
  · exact head_checked298
  · exact head_checked299
  · exact head_checked300
  · exact head_checked301
  · exact head_checked302
  · exact head_checked303

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
