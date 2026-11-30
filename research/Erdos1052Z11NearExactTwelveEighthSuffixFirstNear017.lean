import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head152 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨152, by decide +kernel⟩

private theorem head_152_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head152).drop 0).take 4).all (eighthFourthCheck 57541523965341613 25364273089539473407 head152) = true := by
  decide +kernel

private theorem head_152_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head152).drop 4).take 6).all (eighthFourthCheck 57541523965341613 25364273089539473407 head152) = true := by
  decide +kernel

private theorem head_152_part_2 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head152).drop 10).take 3).all (eighthFourthCheck 57541523965341613 25364273089539473407 head152) = true := by
  decide +kernel

private theorem head_checked152 : eighthHeadCheck 57541523965341613 25364273089539473407 head152 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head152).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head152) = true
  refine all_of_verified_fourth_slice head_152_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head152).drop 4).all (eighthFourthCheck 57541523965341613 25364273089539473407 head152) = true
  refine all_of_verified_fourth_slice head_152_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head152).drop 10).all (eighthFourthCheck 57541523965341613 25364273089539473407 head152) = true
  refine all_of_verified_fourth_slice head_152_part_2 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head152).drop 13).all (eighthFourthCheck 57541523965341613 25364273089539473407 head152) = true
  decide +kernel

private def head153 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨153, by decide +kernel⟩

private theorem head_checked153 : eighthHeadCheck 57541523965341613 25364273089539473407 head153 = true := by
  decide +kernel

private def head154 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨154, by decide +kernel⟩

private theorem head_checked154 : eighthHeadCheck 57541523965341613 25364273089539473407 head154 = true := by
  decide +kernel

private def head155 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨155, by decide +kernel⟩

private theorem head_checked155 : eighthHeadCheck 57541523965341613 25364273089539473407 head155 = true := by
  decide +kernel

private def head156 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨156, by decide +kernel⟩

private theorem head_checked156 : eighthHeadCheck 57541523965341613 25364273089539473407 head156 = true := by
  decide +kernel

theorem firstNear_suffix_slice_017 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 152).take 5).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked152
  · exact head_checked153
  · exact head_checked154
  · exact head_checked155
  · exact head_checked156

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
