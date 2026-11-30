import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head314 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨314, by decide +kernel⟩

private theorem head_314_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head314).drop 0).take 5).all (eighthFourthCheck 57541523965341613 25364273089539473407 head314) = true := by
  decide +kernel

private theorem head_314_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head314).drop 5).take 6).all (eighthFourthCheck 57541523965341613 25364273089539473407 head314) = true := by
  decide +kernel

private theorem head_314_part_2 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head314).drop 11).take 4).all (eighthFourthCheck 57541523965341613 25364273089539473407 head314) = true := by
  decide +kernel

private theorem head_checked314 : eighthHeadCheck 57541523965341613 25364273089539473407 head314 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head314).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head314) = true
  refine all_of_verified_fourth_slice head_314_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head314).drop 5).all (eighthFourthCheck 57541523965341613 25364273089539473407 head314) = true
  refine all_of_verified_fourth_slice head_314_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head314).drop 11).all (eighthFourthCheck 57541523965341613 25364273089539473407 head314) = true
  refine all_of_verified_fourth_slice head_314_part_2 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head314).drop 15).all (eighthFourthCheck 57541523965341613 25364273089539473407 head314) = true
  decide +kernel

private def head315 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨315, by decide +kernel⟩

private theorem head_315_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head315).drop 0).take 6).all (eighthFourthCheck 57541523965341613 25364273089539473407 head315) = true := by
  decide +kernel

private theorem head_315_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head315).drop 6).take 7).all (eighthFourthCheck 57541523965341613 25364273089539473407 head315) = true := by
  decide +kernel

private theorem head_315_part_2 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head315).drop 13).take 1).all (eighthFourthCheck 57541523965341613 25364273089539473407 head315) = true := by
  decide +kernel

private theorem head_checked315 : eighthHeadCheck 57541523965341613 25364273089539473407 head315 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head315).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head315) = true
  refine all_of_verified_fourth_slice head_315_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head315).drop 6).all (eighthFourthCheck 57541523965341613 25364273089539473407 head315) = true
  refine all_of_verified_fourth_slice head_315_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head315).drop 13).all (eighthFourthCheck 57541523965341613 25364273089539473407 head315) = true
  refine all_of_verified_fourth_slice head_315_part_2 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head315).drop 14).all (eighthFourthCheck 57541523965341613 25364273089539473407 head315) = true
  decide +kernel

private def head316 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨316, by decide +kernel⟩

private theorem head_checked316 : eighthHeadCheck 57541523965341613 25364273089539473407 head316 = true := by
  decide +kernel

private def head317 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨317, by decide +kernel⟩

private theorem head_checked317 : eighthHeadCheck 57541523965341613 25364273089539473407 head317 = true := by
  decide +kernel

private def head318 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨318, by decide +kernel⟩

private theorem head_checked318 : eighthHeadCheck 57541523965341613 25364273089539473407 head318 = true := by
  decide +kernel

theorem firstNear_suffix_slice_035 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 314).take 5).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked314
  · exact head_checked315
  · exact head_checked316
  · exact head_checked317
  · exact head_checked318

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
