import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head364 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨364, by decide +kernel⟩

private theorem head_364_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head364).drop 0).take 7).all (eighthFourthCheck 57541523965341613 25364273089539473407 head364) = true := by
  decide +kernel

private theorem head_364_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head364).drop 7).take 7).all (eighthFourthCheck 57541523965341613 25364273089539473407 head364) = true := by
  decide +kernel

private theorem head_checked364 : eighthHeadCheck 57541523965341613 25364273089539473407 head364 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head364).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head364) = true
  refine all_of_verified_fourth_slice head_364_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head364).drop 7).all (eighthFourthCheck 57541523965341613 25364273089539473407 head364) = true
  refine all_of_verified_fourth_slice head_364_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head364).drop 14).all (eighthFourthCheck 57541523965341613 25364273089539473407 head364) = true
  decide +kernel

private def head365 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨365, by decide +kernel⟩

private theorem head_checked365 : eighthHeadCheck 57541523965341613 25364273089539473407 head365 = true := by
  decide +kernel

private def head366 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨366, by decide +kernel⟩

private theorem head_checked366 : eighthHeadCheck 57541523965341613 25364273089539473407 head366 = true := by
  decide +kernel

private def head367 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨367, by decide +kernel⟩

private theorem head_checked367 : eighthHeadCheck 57541523965341613 25364273089539473407 head367 = true := by
  decide +kernel

private def head368 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨368, by decide +kernel⟩

private theorem head_checked368 : eighthHeadCheck 57541523965341613 25364273089539473407 head368 = true := by
  decide +kernel

private def head369 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨369, by decide +kernel⟩

private theorem head_checked369 : eighthHeadCheck 57541523965341613 25364273089539473407 head369 = true := by
  decide +kernel

private def head370 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨370, by decide +kernel⟩

private theorem head_checked370 : eighthHeadCheck 57541523965341613 25364273089539473407 head370 = true := by
  decide +kernel

private def head371 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨371, by decide +kernel⟩

private theorem head_checked371 : eighthHeadCheck 57541523965341613 25364273089539473407 head371 = true := by
  decide +kernel

private def head372 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨372, by decide +kernel⟩

private theorem head_checked372 : eighthHeadCheck 57541523965341613 25364273089539473407 head372 = true := by
  decide +kernel

theorem firstNear_suffix_slice_041 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 364).take 9).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked364
  · exact head_checked365
  · exact head_checked366
  · exact head_checked367
  · exact head_checked368
  · exact head_checked369
  · exact head_checked370
  · exact head_checked371
  · exact head_checked372

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
