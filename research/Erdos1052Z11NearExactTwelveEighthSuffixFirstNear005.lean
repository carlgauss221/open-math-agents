import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head46 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨46, by decide +kernel⟩

private theorem head_checked46 : eighthHeadCheck 57541523965341613 25364273089539473407 head46 = true := by
  decide +kernel

private def head47 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨47, by decide +kernel⟩

private theorem head_checked47 : eighthHeadCheck 57541523965341613 25364273089539473407 head47 = true := by
  decide +kernel

private def head48 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨48, by decide +kernel⟩

private theorem head_checked48 : eighthHeadCheck 57541523965341613 25364273089539473407 head48 = true := by
  decide +kernel

private def head49 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨49, by decide +kernel⟩

private theorem head_checked49 : eighthHeadCheck 57541523965341613 25364273089539473407 head49 = true := by
  decide +kernel

private def head50 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨50, by decide +kernel⟩

private theorem head_checked50 : eighthHeadCheck 57541523965341613 25364273089539473407 head50 = true := by
  decide +kernel

private def head51 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨51, by decide +kernel⟩

private theorem head_checked51 : eighthHeadCheck 57541523965341613 25364273089539473407 head51 = true := by
  decide +kernel

private def head52 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨52, by decide +kernel⟩

private theorem head_checked52 : eighthHeadCheck 57541523965341613 25364273089539473407 head52 = true := by
  decide +kernel

private def head53 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨53, by decide +kernel⟩

private theorem head_53_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head53).drop 0).take 5).all (eighthFourthCheck 57541523965341613 25364273089539473407 head53) = true := by
  decide +kernel

private theorem head_53_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head53).drop 5).take 7).all (eighthFourthCheck 57541523965341613 25364273089539473407 head53) = true := by
  decide +kernel

private theorem head_checked53 : eighthHeadCheck 57541523965341613 25364273089539473407 head53 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head53).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head53) = true
  refine all_of_verified_fourth_slice head_53_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head53).drop 5).all (eighthFourthCheck 57541523965341613 25364273089539473407 head53) = true
  refine all_of_verified_fourth_slice head_53_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head53).drop 12).all (eighthFourthCheck 57541523965341613 25364273089539473407 head53) = true
  decide +kernel

private def head54 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨54, by decide +kernel⟩

private theorem head_checked54 : eighthHeadCheck 57541523965341613 25364273089539473407 head54 = true := by
  decide +kernel

theorem firstNear_suffix_slice_005 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 46).take 9).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked46
  · exact head_checked47
  · exact head_checked48
  · exact head_checked49
  · exact head_checked50
  · exact head_checked51
  · exact head_checked52
  · exact head_checked53
  · exact head_checked54

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
