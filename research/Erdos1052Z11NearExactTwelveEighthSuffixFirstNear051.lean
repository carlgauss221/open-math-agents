import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head474 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨474, by decide +kernel⟩

private theorem head_checked474 : eighthHeadCheck 57541523965341613 25364273089539473407 head474 = true := by
  decide +kernel

private def head475 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨475, by decide +kernel⟩

private theorem head_checked475 : eighthHeadCheck 57541523965341613 25364273089539473407 head475 = true := by
  decide +kernel

private def head476 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨476, by decide +kernel⟩

private theorem head_checked476 : eighthHeadCheck 57541523965341613 25364273089539473407 head476 = true := by
  decide +kernel

private def head477 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨477, by decide +kernel⟩

private theorem head_checked477 : eighthHeadCheck 57541523965341613 25364273089539473407 head477 = true := by
  decide +kernel

private def head478 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨478, by decide +kernel⟩

private theorem head_checked478 : eighthHeadCheck 57541523965341613 25364273089539473407 head478 = true := by
  decide +kernel

private def head479 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨479, by decide +kernel⟩

private theorem head_checked479 : eighthHeadCheck 57541523965341613 25364273089539473407 head479 = true := by
  decide +kernel

private def head480 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨480, by decide +kernel⟩

private theorem head_checked480 : eighthHeadCheck 57541523965341613 25364273089539473407 head480 = true := by
  decide +kernel

private def head481 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨481, by decide +kernel⟩

private theorem head_checked481 : eighthHeadCheck 57541523965341613 25364273089539473407 head481 = true := by
  decide +kernel

private def head482 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨482, by decide +kernel⟩

private theorem head_checked482 : eighthHeadCheck 57541523965341613 25364273089539473407 head482 = true := by
  decide +kernel

private def head483 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨483, by decide +kernel⟩

private theorem head_checked483 : eighthHeadCheck 57541523965341613 25364273089539473407 head483 = true := by
  decide +kernel

private def head484 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨484, by decide +kernel⟩

private theorem head_checked484 : eighthHeadCheck 57541523965341613 25364273089539473407 head484 = true := by
  decide +kernel

private def head485 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨485, by decide +kernel⟩

private theorem head_checked485 : eighthHeadCheck 57541523965341613 25364273089539473407 head485 = true := by
  decide +kernel

private def head486 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨486, by decide +kernel⟩

private theorem head_checked486 : eighthHeadCheck 57541523965341613 25364273089539473407 head486 = true := by
  decide +kernel

theorem firstNear_suffix_slice_051 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 474).take 13).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked474
  · exact head_checked475
  · exact head_checked476
  · exact head_checked477
  · exact head_checked478
  · exact head_checked479
  · exact head_checked480
  · exact head_checked481
  · exact head_checked482
  · exact head_checked483
  · exact head_checked484
  · exact head_checked485
  · exact head_checked486

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
