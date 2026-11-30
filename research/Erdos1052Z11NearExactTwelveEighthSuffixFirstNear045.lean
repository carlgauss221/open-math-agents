import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head408 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨408, by decide +kernel⟩

private theorem head_checked408 : eighthHeadCheck 57541523965341613 25364273089539473407 head408 = true := by
  decide +kernel

private def head409 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨409, by decide +kernel⟩

private theorem head_checked409 : eighthHeadCheck 57541523965341613 25364273089539473407 head409 = true := by
  decide +kernel

private def head410 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨410, by decide +kernel⟩

private theorem head_410_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head410).drop 0).take 5).all (eighthFourthCheck 57541523965341613 25364273089539473407 head410) = true := by
  decide +kernel

private theorem head_410_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head410).drop 5).take 10).all (eighthFourthCheck 57541523965341613 25364273089539473407 head410) = true := by
  decide +kernel

private theorem head_checked410 : eighthHeadCheck 57541523965341613 25364273089539473407 head410 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head410).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head410) = true
  refine all_of_verified_fourth_slice head_410_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head410).drop 5).all (eighthFourthCheck 57541523965341613 25364273089539473407 head410) = true
  refine all_of_verified_fourth_slice head_410_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head410).drop 15).all (eighthFourthCheck 57541523965341613 25364273089539473407 head410) = true
  decide +kernel

private def head411 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨411, by decide +kernel⟩

private theorem head_checked411 : eighthHeadCheck 57541523965341613 25364273089539473407 head411 = true := by
  decide +kernel

private def head412 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨412, by decide +kernel⟩

private theorem head_checked412 : eighthHeadCheck 57541523965341613 25364273089539473407 head412 = true := by
  decide +kernel

theorem firstNear_suffix_slice_045 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 408).take 5).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked408
  · exact head_checked409
  · exact head_checked410
  · exact head_checked411
  · exact head_checked412

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
