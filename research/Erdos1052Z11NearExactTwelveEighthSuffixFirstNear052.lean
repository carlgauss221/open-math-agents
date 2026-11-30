import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head487 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨487, by decide +kernel⟩

private theorem head_checked487 : eighthHeadCheck 57541523965341613 25364273089539473407 head487 = true := by
  decide +kernel

private def head488 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨488, by decide +kernel⟩

private theorem head_checked488 : eighthHeadCheck 57541523965341613 25364273089539473407 head488 = true := by
  decide +kernel

private def head489 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨489, by decide +kernel⟩

private theorem head_checked489 : eighthHeadCheck 57541523965341613 25364273089539473407 head489 = true := by
  decide +kernel

private def head490 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨490, by decide +kernel⟩

private theorem head_checked490 : eighthHeadCheck 57541523965341613 25364273089539473407 head490 = true := by
  decide +kernel

private def head491 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨491, by decide +kernel⟩

private theorem head_checked491 : eighthHeadCheck 57541523965341613 25364273089539473407 head491 = true := by
  decide +kernel

private def head492 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨492, by decide +kernel⟩

private theorem head_checked492 : eighthHeadCheck 57541523965341613 25364273089539473407 head492 = true := by
  decide +kernel

private def head493 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨493, by decide +kernel⟩

private theorem head_checked493 : eighthHeadCheck 57541523965341613 25364273089539473407 head493 = true := by
  decide +kernel

private def head494 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨494, by decide +kernel⟩

private theorem head_checked494 : eighthHeadCheck 57541523965341613 25364273089539473407 head494 = true := by
  decide +kernel

private def head495 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨495, by decide +kernel⟩

private theorem head_checked495 : eighthHeadCheck 57541523965341613 25364273089539473407 head495 = true := by
  decide +kernel

private def head496 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨496, by decide +kernel⟩

private theorem head_checked496 : eighthHeadCheck 57541523965341613 25364273089539473407 head496 = true := by
  decide +kernel

private def head497 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨497, by decide +kernel⟩

private theorem head_checked497 : eighthHeadCheck 57541523965341613 25364273089539473407 head497 = true := by
  decide +kernel

private def head498 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨498, by decide +kernel⟩

private theorem head_checked498 : eighthHeadCheck 57541523965341613 25364273089539473407 head498 = true := by
  decide +kernel

private def head499 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨499, by decide +kernel⟩

private theorem head_checked499 : eighthHeadCheck 57541523965341613 25364273089539473407 head499 = true := by
  decide +kernel

private def head500 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨500, by decide +kernel⟩

private theorem head_checked500 : eighthHeadCheck 57541523965341613 25364273089539473407 head500 = true := by
  decide +kernel

private def head501 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨501, by decide +kernel⟩

private theorem head_checked501 : eighthHeadCheck 57541523965341613 25364273089539473407 head501 = true := by
  decide +kernel

private def head502 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨502, by decide +kernel⟩

private theorem head_502_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head502).drop 0).take 4).all (eighthFourthCheck 57541523965341613 25364273089539473407 head502) = true := by
  decide +kernel

private theorem head_502_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head502).drop 4).take 7).all (eighthFourthCheck 57541523965341613 25364273089539473407 head502) = true := by
  decide +kernel

private theorem head_502_part_2 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head502).drop 11).take 2).all (eighthFourthCheck 57541523965341613 25364273089539473407 head502) = true := by
  decide +kernel

private theorem head_checked502 : eighthHeadCheck 57541523965341613 25364273089539473407 head502 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head502).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head502) = true
  refine all_of_verified_fourth_slice head_502_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head502).drop 4).all (eighthFourthCheck 57541523965341613 25364273089539473407 head502) = true
  refine all_of_verified_fourth_slice head_502_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head502).drop 11).all (eighthFourthCheck 57541523965341613 25364273089539473407 head502) = true
  refine all_of_verified_fourth_slice head_502_part_2 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head502).drop 13).all (eighthFourthCheck 57541523965341613 25364273089539473407 head502) = true
  decide +kernel

theorem firstNear_suffix_slice_052 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 487).take 16).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked487
  · exact head_checked488
  · exact head_checked489
  · exact head_checked490
  · exact head_checked491
  · exact head_checked492
  · exact head_checked493
  · exact head_checked494
  · exact head_checked495
  · exact head_checked496
  · exact head_checked497
  · exact head_checked498
  · exact head_checked499
  · exact head_checked500
  · exact head_checked501
  · exact head_checked502

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
