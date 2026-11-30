import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head89 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨89, by decide +kernel⟩

private theorem head_checked89 : eighthHeadCheck 57541523965341613 25364273089539473407 head89 = true := by
  decide +kernel

private def head90 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨90, by decide +kernel⟩

private theorem head_checked90 : eighthHeadCheck 57541523965341613 25364273089539473407 head90 = true := by
  decide +kernel

private def head91 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨91, by decide +kernel⟩

private theorem head_checked91 : eighthHeadCheck 57541523965341613 25364273089539473407 head91 = true := by
  decide +kernel

private def head92 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨92, by decide +kernel⟩

private theorem head_checked92 : eighthHeadCheck 57541523965341613 25364273089539473407 head92 = true := by
  decide +kernel

private def head93 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨93, by decide +kernel⟩

private theorem head_checked93 : eighthHeadCheck 57541523965341613 25364273089539473407 head93 = true := by
  decide +kernel

private def head94 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨94, by decide +kernel⟩

private theorem head_checked94 : eighthHeadCheck 57541523965341613 25364273089539473407 head94 = true := by
  decide +kernel

private def head95 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨95, by decide +kernel⟩

private theorem head_checked95 : eighthHeadCheck 57541523965341613 25364273089539473407 head95 = true := by
  decide +kernel

private def head96 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨96, by decide +kernel⟩

private theorem head_checked96 : eighthHeadCheck 57541523965341613 25364273089539473407 head96 = true := by
  decide +kernel

private def head97 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨97, by decide +kernel⟩

private theorem head_97_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head97).drop 0).take 4).all (eighthFourthCheck 57541523965341613 25364273089539473407 head97) = true := by
  decide +kernel

private theorem head_97_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head97).drop 4).take 10).all (eighthFourthCheck 57541523965341613 25364273089539473407 head97) = true := by
  decide +kernel

private theorem head_checked97 : eighthHeadCheck 57541523965341613 25364273089539473407 head97 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head97).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head97) = true
  refine all_of_verified_fourth_slice head_97_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head97).drop 4).all (eighthFourthCheck 57541523965341613 25364273089539473407 head97) = true
  refine all_of_verified_fourth_slice head_97_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head97).drop 14).all (eighthFourthCheck 57541523965341613 25364273089539473407 head97) = true
  decide +kernel

private def head98 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨98, by decide +kernel⟩

private theorem head_checked98 : eighthHeadCheck 57541523965341613 25364273089539473407 head98 = true := by
  decide +kernel

theorem firstNear_suffix_slice_010 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 89).take 10).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked89
  · exact head_checked90
  · exact head_checked91
  · exact head_checked92
  · exact head_checked93
  · exact head_checked94
  · exact head_checked95
  · exact head_checked96
  · exact head_checked97
  · exact head_checked98

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
