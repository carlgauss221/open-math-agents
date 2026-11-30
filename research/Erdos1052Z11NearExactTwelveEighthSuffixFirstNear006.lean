import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head55 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨55, by decide +kernel⟩

private theorem head_checked55 : eighthHeadCheck 57541523965341613 25364273089539473407 head55 = true := by
  decide +kernel

private def head56 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨56, by decide +kernel⟩

private theorem head_checked56 : eighthHeadCheck 57541523965341613 25364273089539473407 head56 = true := by
  decide +kernel

private def head57 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨57, by decide +kernel⟩

private theorem head_checked57 : eighthHeadCheck 57541523965341613 25364273089539473407 head57 = true := by
  decide +kernel

private def head58 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨58, by decide +kernel⟩

private theorem head_checked58 : eighthHeadCheck 57541523965341613 25364273089539473407 head58 = true := by
  decide +kernel

private def head59 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨59, by decide +kernel⟩

private theorem head_checked59 : eighthHeadCheck 57541523965341613 25364273089539473407 head59 = true := by
  decide +kernel

private def head60 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨60, by decide +kernel⟩

private theorem head_checked60 : eighthHeadCheck 57541523965341613 25364273089539473407 head60 = true := by
  decide +kernel

private def head61 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨61, by decide +kernel⟩

private theorem head_61_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head61).drop 0).take 4).all (eighthFourthCheck 57541523965341613 25364273089539473407 head61) = true := by
  decide +kernel

private theorem head_61_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head61).drop 4).take 7).all (eighthFourthCheck 57541523965341613 25364273089539473407 head61) = true := by
  decide +kernel

private theorem head_61_part_2 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head61).drop 11).take 2).all (eighthFourthCheck 57541523965341613 25364273089539473407 head61) = true := by
  decide +kernel

private theorem head_checked61 : eighthHeadCheck 57541523965341613 25364273089539473407 head61 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head61).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head61) = true
  refine all_of_verified_fourth_slice head_61_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head61).drop 4).all (eighthFourthCheck 57541523965341613 25364273089539473407 head61) = true
  refine all_of_verified_fourth_slice head_61_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head61).drop 11).all (eighthFourthCheck 57541523965341613 25364273089539473407 head61) = true
  refine all_of_verified_fourth_slice head_61_part_2 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head61).drop 13).all (eighthFourthCheck 57541523965341613 25364273089539473407 head61) = true
  decide +kernel

private def head62 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨62, by decide +kernel⟩

private theorem head_checked62 : eighthHeadCheck 57541523965341613 25364273089539473407 head62 = true := by
  decide +kernel

theorem firstNear_suffix_slice_006 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 55).take 8).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked55
  · exact head_checked56
  · exact head_checked57
  · exact head_checked58
  · exact head_checked59
  · exact head_checked60
  · exact head_checked61
  · exact head_checked62

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
