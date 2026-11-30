import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head399 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨399, by decide +kernel⟩

private theorem head_checked399 : eighthHeadCheck 57541523965341613 25364273089539473407 head399 = true := by
  decide +kernel

private def head400 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨400, by decide +kernel⟩

private theorem head_checked400 : eighthHeadCheck 57541523965341613 25364273089539473407 head400 = true := by
  decide +kernel

private def head401 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨401, by decide +kernel⟩

private theorem head_checked401 : eighthHeadCheck 57541523965341613 25364273089539473407 head401 = true := by
  decide +kernel

private def head402 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨402, by decide +kernel⟩

private theorem head_checked402 : eighthHeadCheck 57541523965341613 25364273089539473407 head402 = true := by
  decide +kernel

private def head403 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨403, by decide +kernel⟩

private theorem head_checked403 : eighthHeadCheck 57541523965341613 25364273089539473407 head403 = true := by
  decide +kernel

private def head404 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨404, by decide +kernel⟩

private theorem head_checked404 : eighthHeadCheck 57541523965341613 25364273089539473407 head404 = true := by
  decide +kernel

private def head405 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨405, by decide +kernel⟩

private theorem head_checked405 : eighthHeadCheck 57541523965341613 25364273089539473407 head405 = true := by
  decide +kernel

private def head406 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨406, by decide +kernel⟩

private theorem head_checked406 : eighthHeadCheck 57541523965341613 25364273089539473407 head406 = true := by
  decide +kernel

private def head407 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨407, by decide +kernel⟩

private theorem head_407_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head407).drop 0).take 6).all (eighthFourthCheck 57541523965341613 25364273089539473407 head407) = true := by
  decide +kernel

private theorem head_407_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head407).drop 6).take 10).all (eighthFourthCheck 57541523965341613 25364273089539473407 head407) = true := by
  decide +kernel

private theorem head_checked407 : eighthHeadCheck 57541523965341613 25364273089539473407 head407 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head407).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head407) = true
  refine all_of_verified_fourth_slice head_407_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head407).drop 6).all (eighthFourthCheck 57541523965341613 25364273089539473407 head407) = true
  refine all_of_verified_fourth_slice head_407_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head407).drop 16).all (eighthFourthCheck 57541523965341613 25364273089539473407 head407) = true
  decide +kernel

theorem firstNear_suffix_slice_044 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 399).take 9).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked399
  · exact head_checked400
  · exact head_checked401
  · exact head_checked402
  · exact head_checked403
  · exact head_checked404
  · exact head_checked405
  · exact head_checked406
  · exact head_checked407

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
