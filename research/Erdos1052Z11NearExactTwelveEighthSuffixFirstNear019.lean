import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head166 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨166, by decide +kernel⟩

private theorem head_checked166 : eighthHeadCheck 57541523965341613 25364273089539473407 head166 = true := by
  decide +kernel

private def head167 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨167, by decide +kernel⟩

private theorem head_checked167 : eighthHeadCheck 57541523965341613 25364273089539473407 head167 = true := by
  decide +kernel

private def head168 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨168, by decide +kernel⟩

private theorem head_checked168 : eighthHeadCheck 57541523965341613 25364273089539473407 head168 = true := by
  decide +kernel

private def head169 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨169, by decide +kernel⟩

private theorem head_checked169 : eighthHeadCheck 57541523965341613 25364273089539473407 head169 = true := by
  decide +kernel

private def head170 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨170, by decide +kernel⟩

private theorem head_checked170 : eighthHeadCheck 57541523965341613 25364273089539473407 head170 = true := by
  decide +kernel

private def head171 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨171, by decide +kernel⟩

private theorem head_checked171 : eighthHeadCheck 57541523965341613 25364273089539473407 head171 = true := by
  decide +kernel

private def head172 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨172, by decide +kernel⟩

private theorem head_checked172 : eighthHeadCheck 57541523965341613 25364273089539473407 head172 = true := by
  decide +kernel

theorem firstNear_suffix_slice_019 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 166).take 7).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked166
  · exact head_checked167
  · exact head_checked168
  · exact head_checked169
  · exact head_checked170
  · exact head_checked171
  · exact head_checked172

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
