import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head284 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨284, by decide +kernel⟩

private theorem head_checked284 : eighthHeadCheck 57541523965341613 25364273089539473407 head284 = true := by
  decide +kernel

private def head285 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨285, by decide +kernel⟩

private theorem head_checked285 : eighthHeadCheck 57541523965341613 25364273089539473407 head285 = true := by
  decide +kernel

private def head286 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨286, by decide +kernel⟩

private theorem head_checked286 : eighthHeadCheck 57541523965341613 25364273089539473407 head286 = true := by
  decide +kernel

private def head287 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨287, by decide +kernel⟩

private theorem head_checked287 : eighthHeadCheck 57541523965341613 25364273089539473407 head287 = true := by
  decide +kernel

private def head288 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨288, by decide +kernel⟩

private theorem head_checked288 : eighthHeadCheck 57541523965341613 25364273089539473407 head288 = true := by
  decide +kernel

private def head289 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨289, by decide +kernel⟩

private theorem head_checked289 : eighthHeadCheck 57541523965341613 25364273089539473407 head289 = true := by
  decide +kernel

private def head290 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨290, by decide +kernel⟩

private theorem head_checked290 : eighthHeadCheck 57541523965341613 25364273089539473407 head290 = true := by
  decide +kernel

private def head291 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨291, by decide +kernel⟩

private theorem head_checked291 : eighthHeadCheck 57541523965341613 25364273089539473407 head291 = true := by
  decide +kernel

private def head292 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨292, by decide +kernel⟩

private theorem head_checked292 : eighthHeadCheck 57541523965341613 25364273089539473407 head292 = true := by
  decide +kernel

private def head293 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨293, by decide +kernel⟩

private theorem head_checked293 : eighthHeadCheck 57541523965341613 25364273089539473407 head293 = true := by
  decide +kernel

theorem firstNear_suffix_slice_031 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 284).take 10).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked284
  · exact head_checked285
  · exact head_checked286
  · exact head_checked287
  · exact head_checked288
  · exact head_checked289
  · exact head_checked290
  · exact head_checked291
  · exact head_checked292
  · exact head_checked293

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
