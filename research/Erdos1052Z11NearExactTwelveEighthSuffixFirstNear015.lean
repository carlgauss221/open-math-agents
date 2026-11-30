import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head139 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨139, by decide +kernel⟩

private theorem head_checked139 : eighthHeadCheck 57541523965341613 25364273089539473407 head139 = true := by
  decide +kernel

private def head140 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨140, by decide +kernel⟩

private theorem head_checked140 : eighthHeadCheck 57541523965341613 25364273089539473407 head140 = true := by
  decide +kernel

private def head141 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨141, by decide +kernel⟩

private theorem head_checked141 : eighthHeadCheck 57541523965341613 25364273089539473407 head141 = true := by
  decide +kernel

private def head142 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨142, by decide +kernel⟩

private theorem head_checked142 : eighthHeadCheck 57541523965341613 25364273089539473407 head142 = true := by
  decide +kernel

private def head143 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨143, by decide +kernel⟩

private theorem head_checked143 : eighthHeadCheck 57541523965341613 25364273089539473407 head143 = true := by
  decide +kernel

private def head144 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨144, by decide +kernel⟩

private theorem head_checked144 : eighthHeadCheck 57541523965341613 25364273089539473407 head144 = true := by
  decide +kernel

private def head145 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨145, by decide +kernel⟩

private theorem head_checked145 : eighthHeadCheck 57541523965341613 25364273089539473407 head145 = true := by
  decide +kernel

private def head146 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨146, by decide +kernel⟩

private theorem head_checked146 : eighthHeadCheck 57541523965341613 25364273089539473407 head146 = true := by
  decide +kernel

private def head147 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨147, by decide +kernel⟩

private theorem head_checked147 : eighthHeadCheck 57541523965341613 25364273089539473407 head147 = true := by
  decide +kernel

private def head148 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨148, by decide +kernel⟩

private theorem head_checked148 : eighthHeadCheck 57541523965341613 25364273089539473407 head148 = true := by
  decide +kernel

theorem firstNear_suffix_slice_015 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 139).take 10).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked139
  · exact head_checked140
  · exact head_checked141
  · exact head_checked142
  · exact head_checked143
  · exact head_checked144
  · exact head_checked145
  · exact head_checked146
  · exact head_checked147
  · exact head_checked148

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
