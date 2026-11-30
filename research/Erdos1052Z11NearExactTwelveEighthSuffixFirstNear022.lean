import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head192 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨192, by decide +kernel⟩

private theorem head_checked192 : eighthHeadCheck 57541523965341613 25364273089539473407 head192 = true := by
  decide +kernel

private def head193 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨193, by decide +kernel⟩

private theorem head_checked193 : eighthHeadCheck 57541523965341613 25364273089539473407 head193 = true := by
  decide +kernel

private def head194 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨194, by decide +kernel⟩

private theorem head_194_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head194).drop 0).take 4).all (eighthFourthCheck 57541523965341613 25364273089539473407 head194) = true := by
  decide +kernel

private theorem head_194_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head194).drop 4).take 8).all (eighthFourthCheck 57541523965341613 25364273089539473407 head194) = true := by
  decide +kernel

private theorem head_checked194 : eighthHeadCheck 57541523965341613 25364273089539473407 head194 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head194).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head194) = true
  refine all_of_verified_fourth_slice head_194_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head194).drop 4).all (eighthFourthCheck 57541523965341613 25364273089539473407 head194) = true
  refine all_of_verified_fourth_slice head_194_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head194).drop 12).all (eighthFourthCheck 57541523965341613 25364273089539473407 head194) = true
  decide +kernel

private def head195 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨195, by decide +kernel⟩

private theorem head_checked195 : eighthHeadCheck 57541523965341613 25364273089539473407 head195 = true := by
  decide +kernel

private def head196 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨196, by decide +kernel⟩

private theorem head_196_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head196).drop 0).take 5).all (eighthFourthCheck 57541523965341613 25364273089539473407 head196) = true := by
  decide +kernel

private theorem head_196_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head196).drop 5).take 9).all (eighthFourthCheck 57541523965341613 25364273089539473407 head196) = true := by
  decide +kernel

private theorem head_checked196 : eighthHeadCheck 57541523965341613 25364273089539473407 head196 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head196).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head196) = true
  refine all_of_verified_fourth_slice head_196_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head196).drop 5).all (eighthFourthCheck 57541523965341613 25364273089539473407 head196) = true
  refine all_of_verified_fourth_slice head_196_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head196).drop 14).all (eighthFourthCheck 57541523965341613 25364273089539473407 head196) = true
  decide +kernel

theorem firstNear_suffix_slice_022 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 192).take 5).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked192
  · exact head_checked193
  · exact head_checked194
  · exact head_checked195
  · exact head_checked196

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
