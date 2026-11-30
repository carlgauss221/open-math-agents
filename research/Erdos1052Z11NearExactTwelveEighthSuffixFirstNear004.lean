import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head39 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨39, by decide +kernel⟩

private theorem head_checked39 : eighthHeadCheck 57541523965341613 25364273089539473407 head39 = true := by
  decide +kernel

private def head40 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨40, by decide +kernel⟩

private theorem head_checked40 : eighthHeadCheck 57541523965341613 25364273089539473407 head40 = true := by
  decide +kernel

private def head41 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨41, by decide +kernel⟩

private theorem head_41_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head41).drop 0).take 5).all (eighthFourthCheck 57541523965341613 25364273089539473407 head41) = true := by
  decide +kernel

private theorem head_41_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head41).drop 5).take 8).all (eighthFourthCheck 57541523965341613 25364273089539473407 head41) = true := by
  decide +kernel

private theorem head_41_part_2 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head41).drop 13).take 3).all (eighthFourthCheck 57541523965341613 25364273089539473407 head41) = true := by
  decide +kernel

private theorem head_checked41 : eighthHeadCheck 57541523965341613 25364273089539473407 head41 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head41).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head41) = true
  refine all_of_verified_fourth_slice head_41_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head41).drop 5).all (eighthFourthCheck 57541523965341613 25364273089539473407 head41) = true
  refine all_of_verified_fourth_slice head_41_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head41).drop 13).all (eighthFourthCheck 57541523965341613 25364273089539473407 head41) = true
  refine all_of_verified_fourth_slice head_41_part_2 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head41).drop 16).all (eighthFourthCheck 57541523965341613 25364273089539473407 head41) = true
  decide +kernel

private def head42 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨42, by decide +kernel⟩

private theorem head_checked42 : eighthHeadCheck 57541523965341613 25364273089539473407 head42 = true := by
  decide +kernel

private def head43 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨43, by decide +kernel⟩

private theorem head_checked43 : eighthHeadCheck 57541523965341613 25364273089539473407 head43 = true := by
  decide +kernel

private def head44 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨44, by decide +kernel⟩

private theorem head_checked44 : eighthHeadCheck 57541523965341613 25364273089539473407 head44 = true := by
  decide +kernel

private def head45 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨45, by decide +kernel⟩

private theorem head_checked45 : eighthHeadCheck 57541523965341613 25364273089539473407 head45 = true := by
  decide +kernel

theorem firstNear_suffix_slice_004 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 39).take 7).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked39
  · exact head_checked40
  · exact head_checked41
  · exact head_checked42
  · exact head_checked43
  · exact head_checked44
  · exact head_checked45

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
