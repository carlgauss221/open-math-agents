import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head413 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨413, by decide +kernel⟩

private theorem head_checked413 : eighthHeadCheck 57541523965341613 25364273089539473407 head413 = true := by
  decide +kernel

private def head414 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨414, by decide +kernel⟩

private theorem head_checked414 : eighthHeadCheck 57541523965341613 25364273089539473407 head414 = true := by
  decide +kernel

private def head415 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨415, by decide +kernel⟩

private theorem head_checked415 : eighthHeadCheck 57541523965341613 25364273089539473407 head415 = true := by
  decide +kernel

private def head416 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨416, by decide +kernel⟩

private theorem head_checked416 : eighthHeadCheck 57541523965341613 25364273089539473407 head416 = true := by
  decide +kernel

private def head417 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨417, by decide +kernel⟩

private theorem head_checked417 : eighthHeadCheck 57541523965341613 25364273089539473407 head417 = true := by
  decide +kernel

private def head418 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨418, by decide +kernel⟩

private theorem head_checked418 : eighthHeadCheck 57541523965341613 25364273089539473407 head418 = true := by
  decide +kernel

private def head419 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨419, by decide +kernel⟩

private theorem head_checked419 : eighthHeadCheck 57541523965341613 25364273089539473407 head419 = true := by
  decide +kernel

private def head420 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨420, by decide +kernel⟩

private theorem head_checked420 : eighthHeadCheck 57541523965341613 25364273089539473407 head420 = true := by
  decide +kernel

private def head421 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨421, by decide +kernel⟩

private theorem head_checked421 : eighthHeadCheck 57541523965341613 25364273089539473407 head421 = true := by
  decide +kernel

private def head422 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨422, by decide +kernel⟩

private theorem head_checked422 : eighthHeadCheck 57541523965341613 25364273089539473407 head422 = true := by
  decide +kernel

theorem firstNear_suffix_slice_046 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 413).take 10).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked413
  · exact head_checked414
  · exact head_checked415
  · exact head_checked416
  · exact head_checked417
  · exact head_checked418
  · exact head_checked419
  · exact head_checked420
  · exact head_checked421
  · exact head_checked422

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
