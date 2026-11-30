import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head511 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨511, by decide +kernel⟩

private theorem head_checked511 : eighthHeadCheck 57541523965341613 25364273089539473407 head511 = true := by
  decide +kernel

private def head512 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨512, by decide +kernel⟩

private theorem head_checked512 : eighthHeadCheck 57541523965341613 25364273089539473407 head512 = true := by
  decide +kernel

private def head513 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨513, by decide +kernel⟩

private theorem head_checked513 : eighthHeadCheck 57541523965341613 25364273089539473407 head513 = true := by
  decide +kernel

private def head514 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨514, by decide +kernel⟩

private theorem head_checked514 : eighthHeadCheck 57541523965341613 25364273089539473407 head514 = true := by
  decide +kernel

private def head515 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨515, by decide +kernel⟩

private theorem head_checked515 : eighthHeadCheck 57541523965341613 25364273089539473407 head515 = true := by
  decide +kernel

private def head516 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨516, by decide +kernel⟩

private theorem head_checked516 : eighthHeadCheck 57541523965341613 25364273089539473407 head516 = true := by
  decide +kernel

private def head517 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨517, by decide +kernel⟩

private theorem head_checked517 : eighthHeadCheck 57541523965341613 25364273089539473407 head517 = true := by
  decide +kernel

private def head518 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨518, by decide +kernel⟩

private theorem head_checked518 : eighthHeadCheck 57541523965341613 25364273089539473407 head518 = true := by
  decide +kernel

private def head519 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨519, by decide +kernel⟩

private theorem head_checked519 : eighthHeadCheck 57541523965341613 25364273089539473407 head519 = true := by
  decide +kernel

private def head520 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨520, by decide +kernel⟩

private theorem head_checked520 : eighthHeadCheck 57541523965341613 25364273089539473407 head520 = true := by
  decide +kernel

private def head521 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨521, by decide +kernel⟩

private theorem head_checked521 : eighthHeadCheck 57541523965341613 25364273089539473407 head521 = true := by
  decide +kernel

private def head522 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨522, by decide +kernel⟩

private theorem head_checked522 : eighthHeadCheck 57541523965341613 25364273089539473407 head522 = true := by
  decide +kernel

private def head523 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨523, by decide +kernel⟩

private theorem head_checked523 : eighthHeadCheck 57541523965341613 25364273089539473407 head523 = true := by
  decide +kernel

theorem firstNear_suffix_slice_054 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 511).take 13).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked511
  · exact head_checked512
  · exact head_checked513
  · exact head_checked514
  · exact head_checked515
  · exact head_checked516
  · exact head_checked517
  · exact head_checked518
  · exact head_checked519
  · exact head_checked520
  · exact head_checked521
  · exact head_checked522
  · exact head_checked523

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
