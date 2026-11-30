import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head208 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨208, by decide +kernel⟩

private theorem head_checked208 : eighthHeadCheck 57541523965341613 25364273089539473407 head208 = true := by
  decide +kernel

private def head209 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨209, by decide +kernel⟩

private theorem head_checked209 : eighthHeadCheck 57541523965341613 25364273089539473407 head209 = true := by
  decide +kernel

private def head210 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨210, by decide +kernel⟩

private theorem head_checked210 : eighthHeadCheck 57541523965341613 25364273089539473407 head210 = true := by
  decide +kernel

private def head211 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨211, by decide +kernel⟩

private theorem head_211_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head211).drop 0).take 6).all (eighthFourthCheck 57541523965341613 25364273089539473407 head211) = true := by
  decide +kernel

private theorem head_211_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head211).drop 6).take 8).all (eighthFourthCheck 57541523965341613 25364273089539473407 head211) = true := by
  decide +kernel

private theorem head_checked211 : eighthHeadCheck 57541523965341613 25364273089539473407 head211 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head211).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head211) = true
  refine all_of_verified_fourth_slice head_211_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head211).drop 6).all (eighthFourthCheck 57541523965341613 25364273089539473407 head211) = true
  refine all_of_verified_fourth_slice head_211_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head211).drop 14).all (eighthFourthCheck 57541523965341613 25364273089539473407 head211) = true
  decide +kernel

private def head212 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨212, by decide +kernel⟩

private theorem head_checked212 : eighthHeadCheck 57541523965341613 25364273089539473407 head212 = true := by
  decide +kernel

private def head213 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨213, by decide +kernel⟩

private theorem head_checked213 : eighthHeadCheck 57541523965341613 25364273089539473407 head213 = true := by
  decide +kernel

theorem firstNear_suffix_slice_024 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 208).take 6).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked208
  · exact head_checked209
  · exact head_checked210
  · exact head_checked211
  · exact head_checked212
  · exact head_checked213

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
