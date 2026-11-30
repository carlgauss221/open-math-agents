import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head354 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨354, by decide +kernel⟩

private theorem head_354_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head354).drop 0).take 7).all (eighthFourthCheck 57541523965341613 25364273089539473407 head354) = true := by
  decide +kernel

private theorem head_354_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head354).drop 7).take 8).all (eighthFourthCheck 57541523965341613 25364273089539473407 head354) = true := by
  decide +kernel

private theorem head_checked354 : eighthHeadCheck 57541523965341613 25364273089539473407 head354 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head354).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head354) = true
  refine all_of_verified_fourth_slice head_354_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head354).drop 7).all (eighthFourthCheck 57541523965341613 25364273089539473407 head354) = true
  refine all_of_verified_fourth_slice head_354_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head354).drop 15).all (eighthFourthCheck 57541523965341613 25364273089539473407 head354) = true
  decide +kernel

private def head355 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨355, by decide +kernel⟩

private theorem head_checked355 : eighthHeadCheck 57541523965341613 25364273089539473407 head355 = true := by
  decide +kernel

private def head356 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨356, by decide +kernel⟩

private theorem head_checked356 : eighthHeadCheck 57541523965341613 25364273089539473407 head356 = true := by
  decide +kernel

private def head357 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨357, by decide +kernel⟩

private theorem head_checked357 : eighthHeadCheck 57541523965341613 25364273089539473407 head357 = true := by
  decide +kernel

private def head358 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨358, by decide +kernel⟩

private theorem head_checked358 : eighthHeadCheck 57541523965341613 25364273089539473407 head358 = true := by
  decide +kernel

private def head359 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨359, by decide +kernel⟩

private theorem head_checked359 : eighthHeadCheck 57541523965341613 25364273089539473407 head359 = true := by
  decide +kernel

private def head360 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨360, by decide +kernel⟩

private theorem head_checked360 : eighthHeadCheck 57541523965341613 25364273089539473407 head360 = true := by
  decide +kernel

private def head361 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨361, by decide +kernel⟩

private theorem head_checked361 : eighthHeadCheck 57541523965341613 25364273089539473407 head361 = true := by
  decide +kernel

private def head362 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨362, by decide +kernel⟩

private theorem head_checked362 : eighthHeadCheck 57541523965341613 25364273089539473407 head362 = true := by
  decide +kernel

private def head363 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨363, by decide +kernel⟩

private theorem head_checked363 : eighthHeadCheck 57541523965341613 25364273089539473407 head363 = true := by
  decide +kernel

theorem firstNear_suffix_slice_040 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 354).take 10).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked354
  · exact head_checked355
  · exact head_checked356
  · exact head_checked357
  · exact head_checked358
  · exact head_checked359
  · exact head_checked360
  · exact head_checked361
  · exact head_checked362
  · exact head_checked363

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
