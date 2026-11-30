import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head335 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨335, by decide +kernel⟩

private theorem head_checked335 : eighthHeadCheck 57541523965341613 25364273089539473407 head335 = true := by
  decide +kernel

private def head336 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨336, by decide +kernel⟩

private theorem head_checked336 : eighthHeadCheck 57541523965341613 25364273089539473407 head336 = true := by
  decide +kernel

private def head337 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨337, by decide +kernel⟩

private theorem head_checked337 : eighthHeadCheck 57541523965341613 25364273089539473407 head337 = true := by
  decide +kernel

private def head338 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨338, by decide +kernel⟩

private theorem head_checked338 : eighthHeadCheck 57541523965341613 25364273089539473407 head338 = true := by
  decide +kernel

private def head339 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨339, by decide +kernel⟩

private theorem head_checked339 : eighthHeadCheck 57541523965341613 25364273089539473407 head339 = true := by
  decide +kernel

private def head340 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨340, by decide +kernel⟩

private theorem head_checked340 : eighthHeadCheck 57541523965341613 25364273089539473407 head340 = true := by
  decide +kernel

private def head341 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨341, by decide +kernel⟩

private theorem head_checked341 : eighthHeadCheck 57541523965341613 25364273089539473407 head341 = true := by
  decide +kernel

private def head342 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨342, by decide +kernel⟩

private theorem head_checked342 : eighthHeadCheck 57541523965341613 25364273089539473407 head342 = true := by
  decide +kernel

private def head343 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨343, by decide +kernel⟩

private theorem head_343_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head343).drop 0).take 7).all (eighthFourthCheck 57541523965341613 25364273089539473407 head343) = true := by
  decide +kernel

private theorem head_343_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head343).drop 7).take 6).all (eighthFourthCheck 57541523965341613 25364273089539473407 head343) = true := by
  decide +kernel

private theorem head_343_part_2 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head343).drop 13).take 2).all (eighthFourthCheck 57541523965341613 25364273089539473407 head343) = true := by
  decide +kernel

private theorem head_checked343 : eighthHeadCheck 57541523965341613 25364273089539473407 head343 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head343).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head343) = true
  refine all_of_verified_fourth_slice head_343_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head343).drop 7).all (eighthFourthCheck 57541523965341613 25364273089539473407 head343) = true
  refine all_of_verified_fourth_slice head_343_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head343).drop 13).all (eighthFourthCheck 57541523965341613 25364273089539473407 head343) = true
  refine all_of_verified_fourth_slice head_343_part_2 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head343).drop 15).all (eighthFourthCheck 57541523965341613 25364273089539473407 head343) = true
  decide +kernel

theorem firstNear_suffix_slice_038 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 335).take 9).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked335
  · exact head_checked336
  · exact head_checked337
  · exact head_checked338
  · exact head_checked339
  · exact head_checked340
  · exact head_checked341
  · exact head_checked342
  · exact head_checked343

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
