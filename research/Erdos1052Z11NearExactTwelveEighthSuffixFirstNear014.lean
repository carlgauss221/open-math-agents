import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head131 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨131, by decide +kernel⟩

private theorem head_checked131 : eighthHeadCheck 57541523965341613 25364273089539473407 head131 = true := by
  decide +kernel

private def head132 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨132, by decide +kernel⟩

private theorem head_checked132 : eighthHeadCheck 57541523965341613 25364273089539473407 head132 = true := by
  decide +kernel

private def head133 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨133, by decide +kernel⟩

private theorem head_checked133 : eighthHeadCheck 57541523965341613 25364273089539473407 head133 = true := by
  decide +kernel

private def head134 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨134, by decide +kernel⟩

private theorem head_checked134 : eighthHeadCheck 57541523965341613 25364273089539473407 head134 = true := by
  decide +kernel

private def head135 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨135, by decide +kernel⟩

private theorem head_checked135 : eighthHeadCheck 57541523965341613 25364273089539473407 head135 = true := by
  decide +kernel

private def head136 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨136, by decide +kernel⟩

private theorem head_checked136 : eighthHeadCheck 57541523965341613 25364273089539473407 head136 = true := by
  decide +kernel

private def head137 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨137, by decide +kernel⟩

private theorem head_checked137 : eighthHeadCheck 57541523965341613 25364273089539473407 head137 = true := by
  decide +kernel

private def head138 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨138, by decide +kernel⟩

private theorem head_checked138 : eighthHeadCheck 57541523965341613 25364273089539473407 head138 = true := by
  decide +kernel

theorem firstNear_suffix_slice_014 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 131).take 8).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked131
  · exact head_checked132
  · exact head_checked133
  · exact head_checked134
  · exact head_checked135
  · exact head_checked136
  · exact head_checked137
  · exact head_checked138

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
