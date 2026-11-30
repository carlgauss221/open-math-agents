import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head373 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨373, by decide +kernel⟩

private theorem head_checked373 : eighthHeadCheck 57541523965341613 25364273089539473407 head373 = true := by
  decide +kernel

private def head374 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨374, by decide +kernel⟩

private theorem head_checked374 : eighthHeadCheck 57541523965341613 25364273089539473407 head374 = true := by
  decide +kernel

private def head375 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨375, by decide +kernel⟩

private theorem head_checked375 : eighthHeadCheck 57541523965341613 25364273089539473407 head375 = true := by
  decide +kernel

private def head376 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨376, by decide +kernel⟩

private theorem head_checked376 : eighthHeadCheck 57541523965341613 25364273089539473407 head376 = true := by
  decide +kernel

private def head377 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨377, by decide +kernel⟩

private theorem head_checked377 : eighthHeadCheck 57541523965341613 25364273089539473407 head377 = true := by
  decide +kernel

private def head378 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨378, by decide +kernel⟩

private theorem head_checked378 : eighthHeadCheck 57541523965341613 25364273089539473407 head378 = true := by
  decide +kernel

private def head379 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨379, by decide +kernel⟩

private theorem head_checked379 : eighthHeadCheck 57541523965341613 25364273089539473407 head379 = true := by
  decide +kernel

private def head380 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨380, by decide +kernel⟩

private theorem head_checked380 : eighthHeadCheck 57541523965341613 25364273089539473407 head380 = true := by
  decide +kernel

private def head381 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨381, by decide +kernel⟩

private theorem head_381_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head381).drop 0).take 4).all (eighthFourthCheck 57541523965341613 25364273089539473407 head381) = true := by
  decide +kernel

private theorem head_381_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head381).drop 4).take 6).all (eighthFourthCheck 57541523965341613 25364273089539473407 head381) = true := by
  decide +kernel

private theorem head_checked381 : eighthHeadCheck 57541523965341613 25364273089539473407 head381 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head381).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head381) = true
  refine all_of_verified_fourth_slice head_381_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head381).drop 4).all (eighthFourthCheck 57541523965341613 25364273089539473407 head381) = true
  refine all_of_verified_fourth_slice head_381_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head381).drop 10).all (eighthFourthCheck 57541523965341613 25364273089539473407 head381) = true
  decide +kernel

private def head382 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨382, by decide +kernel⟩

private theorem head_checked382 : eighthHeadCheck 57541523965341613 25364273089539473407 head382 = true := by
  decide +kernel

private def head383 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨383, by decide +kernel⟩

private theorem head_checked383 : eighthHeadCheck 57541523965341613 25364273089539473407 head383 = true := by
  decide +kernel

theorem firstNear_suffix_slice_042 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 373).take 11).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked373
  · exact head_checked374
  · exact head_checked375
  · exact head_checked376
  · exact head_checked377
  · exact head_checked378
  · exact head_checked379
  · exact head_checked380
  · exact head_checked381
  · exact head_checked382
  · exact head_checked383

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
