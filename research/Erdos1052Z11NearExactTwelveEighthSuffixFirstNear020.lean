import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head173 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨173, by decide +kernel⟩

private theorem head_checked173 : eighthHeadCheck 57541523965341613 25364273089539473407 head173 = true := by
  decide +kernel

private def head174 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨174, by decide +kernel⟩

private theorem head_checked174 : eighthHeadCheck 57541523965341613 25364273089539473407 head174 = true := by
  decide +kernel

private def head175 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨175, by decide +kernel⟩

private theorem head_checked175 : eighthHeadCheck 57541523965341613 25364273089539473407 head175 = true := by
  decide +kernel

private def head176 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨176, by decide +kernel⟩

private theorem head_checked176 : eighthHeadCheck 57541523965341613 25364273089539473407 head176 = true := by
  decide +kernel

private def head177 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨177, by decide +kernel⟩

private theorem head_checked177 : eighthHeadCheck 57541523965341613 25364273089539473407 head177 = true := by
  decide +kernel

private def head178 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨178, by decide +kernel⟩

private theorem head_checked178 : eighthHeadCheck 57541523965341613 25364273089539473407 head178 = true := by
  decide +kernel

private def head179 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨179, by decide +kernel⟩

private theorem head_checked179 : eighthHeadCheck 57541523965341613 25364273089539473407 head179 = true := by
  decide +kernel

private def head180 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨180, by decide +kernel⟩

private theorem head_checked180 : eighthHeadCheck 57541523965341613 25364273089539473407 head180 = true := by
  decide +kernel

private def head181 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨181, by decide +kernel⟩

private theorem head_181_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head181).drop 0).take 4).all (eighthFourthCheck 57541523965341613 25364273089539473407 head181) = true := by
  decide +kernel

private theorem head_181_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head181).drop 4).take 8).all (eighthFourthCheck 57541523965341613 25364273089539473407 head181) = true := by
  decide +kernel

private theorem head_checked181 : eighthHeadCheck 57541523965341613 25364273089539473407 head181 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head181).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head181) = true
  refine all_of_verified_fourth_slice head_181_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head181).drop 4).all (eighthFourthCheck 57541523965341613 25364273089539473407 head181) = true
  refine all_of_verified_fourth_slice head_181_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head181).drop 12).all (eighthFourthCheck 57541523965341613 25364273089539473407 head181) = true
  decide +kernel

theorem firstNear_suffix_slice_020 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 173).take 9).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked173
  · exact head_checked174
  · exact head_checked175
  · exact head_checked176
  · exact head_checked177
  · exact head_checked178
  · exact head_checked179
  · exact head_checked180
  · exact head_checked181

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
