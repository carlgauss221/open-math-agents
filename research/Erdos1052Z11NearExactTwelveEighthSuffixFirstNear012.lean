import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head109 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨109, by decide +kernel⟩

private theorem head_checked109 : eighthHeadCheck 57541523965341613 25364273089539473407 head109 = true := by
  decide +kernel

private def head110 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨110, by decide +kernel⟩

private theorem head_checked110 : eighthHeadCheck 57541523965341613 25364273089539473407 head110 = true := by
  decide +kernel

private def head111 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨111, by decide +kernel⟩

private theorem head_checked111 : eighthHeadCheck 57541523965341613 25364273089539473407 head111 = true := by
  decide +kernel

private def head112 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨112, by decide +kernel⟩

private theorem head_checked112 : eighthHeadCheck 57541523965341613 25364273089539473407 head112 = true := by
  decide +kernel

private def head113 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨113, by decide +kernel⟩

private theorem head_checked113 : eighthHeadCheck 57541523965341613 25364273089539473407 head113 = true := by
  decide +kernel

private def head114 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨114, by decide +kernel⟩

private theorem head_checked114 : eighthHeadCheck 57541523965341613 25364273089539473407 head114 = true := by
  decide +kernel

private def head115 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨115, by decide +kernel⟩

private theorem head_checked115 : eighthHeadCheck 57541523965341613 25364273089539473407 head115 = true := by
  decide +kernel

private def head116 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨116, by decide +kernel⟩

private theorem head_checked116 : eighthHeadCheck 57541523965341613 25364273089539473407 head116 = true := by
  decide +kernel

private def head117 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨117, by decide +kernel⟩

private theorem head_checked117 : eighthHeadCheck 57541523965341613 25364273089539473407 head117 = true := by
  decide +kernel

private def head118 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨118, by decide +kernel⟩

private theorem head_checked118 : eighthHeadCheck 57541523965341613 25364273089539473407 head118 = true := by
  decide +kernel

private def head119 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨119, by decide +kernel⟩

private theorem head_checked119 : eighthHeadCheck 57541523965341613 25364273089539473407 head119 = true := by
  decide +kernel

private def head120 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨120, by decide +kernel⟩

private theorem head_checked120 : eighthHeadCheck 57541523965341613 25364273089539473407 head120 = true := by
  decide +kernel

private def head121 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨121, by decide +kernel⟩

private theorem head_checked121 : eighthHeadCheck 57541523965341613 25364273089539473407 head121 = true := by
  decide +kernel

theorem firstNear_suffix_slice_012 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 109).take 13).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked109
  · exact head_checked110
  · exact head_checked111
  · exact head_checked112
  · exact head_checked113
  · exact head_checked114
  · exact head_checked115
  · exact head_checked116
  · exact head_checked117
  · exact head_checked118
  · exact head_checked119
  · exact head_checked120
  · exact head_checked121

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
