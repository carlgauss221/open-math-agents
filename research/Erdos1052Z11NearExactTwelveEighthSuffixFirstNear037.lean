import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head329 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨329, by decide +kernel⟩

private theorem head_329_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head329).drop 0).take 5).all (eighthFourthCheck 57541523965341613 25364273089539473407 head329) = true := by
  decide +kernel

private theorem head_329_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head329).drop 5).take 7).all (eighthFourthCheck 57541523965341613 25364273089539473407 head329) = true := by
  decide +kernel

private theorem head_checked329 : eighthHeadCheck 57541523965341613 25364273089539473407 head329 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head329).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head329) = true
  refine all_of_verified_fourth_slice head_329_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head329).drop 5).all (eighthFourthCheck 57541523965341613 25364273089539473407 head329) = true
  refine all_of_verified_fourth_slice head_329_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head329).drop 12).all (eighthFourthCheck 57541523965341613 25364273089539473407 head329) = true
  decide +kernel

private def head330 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨330, by decide +kernel⟩

private theorem head_checked330 : eighthHeadCheck 57541523965341613 25364273089539473407 head330 = true := by
  decide +kernel

private def head331 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨331, by decide +kernel⟩

private theorem head_checked331 : eighthHeadCheck 57541523965341613 25364273089539473407 head331 = true := by
  decide +kernel

private def head332 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨332, by decide +kernel⟩

private theorem head_checked332 : eighthHeadCheck 57541523965341613 25364273089539473407 head332 = true := by
  decide +kernel

private def head333 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨333, by decide +kernel⟩

private theorem head_checked333 : eighthHeadCheck 57541523965341613 25364273089539473407 head333 = true := by
  decide +kernel

private def head334 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨334, by decide +kernel⟩

private theorem head_checked334 : eighthHeadCheck 57541523965341613 25364273089539473407 head334 = true := by
  decide +kernel

theorem firstNear_suffix_slice_037 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 329).take 6).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked329
  · exact head_checked330
  · exact head_checked331
  · exact head_checked332
  · exact head_checked333
  · exact head_checked334

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
