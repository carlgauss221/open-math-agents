import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head308 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨308, by decide +kernel⟩

private theorem head_checked308 : eighthHeadCheck 57541523965341613 25364273089539473407 head308 = true := by
  decide +kernel

private def head309 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨309, by decide +kernel⟩

private theorem head_checked309 : eighthHeadCheck 57541523965341613 25364273089539473407 head309 = true := by
  decide +kernel

private def head310 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨310, by decide +kernel⟩

private theorem head_checked310 : eighthHeadCheck 57541523965341613 25364273089539473407 head310 = true := by
  decide +kernel

private def head311 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨311, by decide +kernel⟩

private theorem head_checked311 : eighthHeadCheck 57541523965341613 25364273089539473407 head311 = true := by
  decide +kernel

private def head312 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨312, by decide +kernel⟩

private theorem head_checked312 : eighthHeadCheck 57541523965341613 25364273089539473407 head312 = true := by
  decide +kernel

private def head313 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨313, by decide +kernel⟩

private theorem head_313_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head313).drop 0).take 4).all (eighthFourthCheck 57541523965341613 25364273089539473407 head313) = true := by
  decide +kernel

private theorem head_313_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head313).drop 4).take 4).all (eighthFourthCheck 57541523965341613 25364273089539473407 head313) = true := by
  decide +kernel

private theorem head_313_part_2 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head313).drop 8).take 5).all (eighthFourthCheck 57541523965341613 25364273089539473407 head313) = true := by
  decide +kernel

private theorem head_checked313 : eighthHeadCheck 57541523965341613 25364273089539473407 head313 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head313).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head313) = true
  refine all_of_verified_fourth_slice head_313_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head313).drop 4).all (eighthFourthCheck 57541523965341613 25364273089539473407 head313) = true
  refine all_of_verified_fourth_slice head_313_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head313).drop 8).all (eighthFourthCheck 57541523965341613 25364273089539473407 head313) = true
  refine all_of_verified_fourth_slice head_313_part_2 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head313).drop 13).all (eighthFourthCheck 57541523965341613 25364273089539473407 head313) = true
  decide +kernel

theorem firstNear_suffix_slice_034 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 308).take 6).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked308
  · exact head_checked309
  · exact head_checked310
  · exact head_checked311
  · exact head_checked312
  · exact head_checked313

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
