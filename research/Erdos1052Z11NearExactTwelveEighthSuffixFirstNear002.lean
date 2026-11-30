import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head11 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨11, by decide +kernel⟩

private theorem head_11_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head11).drop 0).take 4).all (eighthFourthCheck 57541523965341613 25364273089539473407 head11) = true := by
  decide +kernel

private theorem head_11_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head11).drop 4).take 9).all (eighthFourthCheck 57541523965341613 25364273089539473407 head11) = true := by
  decide +kernel

private theorem head_checked11 : eighthHeadCheck 57541523965341613 25364273089539473407 head11 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head11).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head11) = true
  refine all_of_verified_fourth_slice head_11_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head11).drop 4).all (eighthFourthCheck 57541523965341613 25364273089539473407 head11) = true
  refine all_of_verified_fourth_slice head_11_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head11).drop 13).all (eighthFourthCheck 57541523965341613 25364273089539473407 head11) = true
  decide +kernel

private def head12 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨12, by decide +kernel⟩

private theorem head_checked12 : eighthHeadCheck 57541523965341613 25364273089539473407 head12 = true := by
  decide +kernel

private def head13 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨13, by decide +kernel⟩

private theorem head_checked13 : eighthHeadCheck 57541523965341613 25364273089539473407 head13 = true := by
  decide +kernel

private def head14 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨14, by decide +kernel⟩

private theorem head_checked14 : eighthHeadCheck 57541523965341613 25364273089539473407 head14 = true := by
  decide +kernel

private def head15 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨15, by decide +kernel⟩

private theorem head_checked15 : eighthHeadCheck 57541523965341613 25364273089539473407 head15 = true := by
  decide +kernel

private def head16 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨16, by decide +kernel⟩

private theorem head_checked16 : eighthHeadCheck 57541523965341613 25364273089539473407 head16 = true := by
  decide +kernel

private def head17 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨17, by decide +kernel⟩

private theorem head_checked17 : eighthHeadCheck 57541523965341613 25364273089539473407 head17 = true := by
  decide +kernel

private def head18 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨18, by decide +kernel⟩

private theorem head_checked18 : eighthHeadCheck 57541523965341613 25364273089539473407 head18 = true := by
  decide +kernel

private def head19 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨19, by decide +kernel⟩

private theorem head_checked19 : eighthHeadCheck 57541523965341613 25364273089539473407 head19 = true := by
  decide +kernel

theorem firstNear_suffix_slice_002 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 11).take 9).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked11
  · exact head_checked12
  · exact head_checked13
  · exact head_checked14
  · exact head_checked15
  · exact head_checked16
  · exact head_checked17
  · exact head_checked18
  · exact head_checked19

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
