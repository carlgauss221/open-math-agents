import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head436 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨436, by decide +kernel⟩

private theorem head_checked436 : eighthHeadCheck 57541523965341613 25364273089539473407 head436 = true := by
  decide +kernel

private def head437 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨437, by decide +kernel⟩

private theorem head_checked437 : eighthHeadCheck 57541523965341613 25364273089539473407 head437 = true := by
  decide +kernel

private def head438 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨438, by decide +kernel⟩

private theorem head_checked438 : eighthHeadCheck 57541523965341613 25364273089539473407 head438 = true := by
  decide +kernel

private def head439 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨439, by decide +kernel⟩

private theorem head_checked439 : eighthHeadCheck 57541523965341613 25364273089539473407 head439 = true := by
  decide +kernel

private def head440 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨440, by decide +kernel⟩

private theorem head_checked440 : eighthHeadCheck 57541523965341613 25364273089539473407 head440 = true := by
  decide +kernel

private def head441 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨441, by decide +kernel⟩

private theorem head_checked441 : eighthHeadCheck 57541523965341613 25364273089539473407 head441 = true := by
  decide +kernel

private def head442 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨442, by decide +kernel⟩

private theorem head_checked442 : eighthHeadCheck 57541523965341613 25364273089539473407 head442 = true := by
  decide +kernel

private def head443 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨443, by decide +kernel⟩

private theorem head_checked443 : eighthHeadCheck 57541523965341613 25364273089539473407 head443 = true := by
  decide +kernel

private def head444 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨444, by decide +kernel⟩

private theorem head_checked444 : eighthHeadCheck 57541523965341613 25364273089539473407 head444 = true := by
  decide +kernel

private def head445 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨445, by decide +kernel⟩

private theorem head_checked445 : eighthHeadCheck 57541523965341613 25364273089539473407 head445 = true := by
  decide +kernel

private def head446 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨446, by decide +kernel⟩

private theorem head_checked446 : eighthHeadCheck 57541523965341613 25364273089539473407 head446 = true := by
  decide +kernel

private def head447 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨447, by decide +kernel⟩

private theorem head_checked447 : eighthHeadCheck 57541523965341613 25364273089539473407 head447 = true := by
  decide +kernel

private def head448 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨448, by decide +kernel⟩

private theorem head_checked448 : eighthHeadCheck 57541523965341613 25364273089539473407 head448 = true := by
  decide +kernel

private def head449 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨449, by decide +kernel⟩

private theorem head_checked449 : eighthHeadCheck 57541523965341613 25364273089539473407 head449 = true := by
  decide +kernel

private def head450 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨450, by decide +kernel⟩

private theorem head_checked450 : eighthHeadCheck 57541523965341613 25364273089539473407 head450 = true := by
  decide +kernel

private def head451 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨451, by decide +kernel⟩

private theorem head_checked451 : eighthHeadCheck 57541523965341613 25364273089539473407 head451 = true := by
  decide +kernel

private def head452 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨452, by decide +kernel⟩

private theorem head_checked452 : eighthHeadCheck 57541523965341613 25364273089539473407 head452 = true := by
  decide +kernel

theorem firstNear_suffix_slice_048 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 436).take 17).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked436
  · exact head_checked437
  · exact head_checked438
  · exact head_checked439
  · exact head_checked440
  · exact head_checked441
  · exact head_checked442
  · exact head_checked443
  · exact head_checked444
  · exact head_checked445
  · exact head_checked446
  · exact head_checked447
  · exact head_checked448
  · exact head_checked449
  · exact head_checked450
  · exact head_checked451
  · exact head_checked452

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
