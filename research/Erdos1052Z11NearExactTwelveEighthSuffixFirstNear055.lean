import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head524 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨524, by decide +kernel⟩

private theorem head_checked524 : eighthHeadCheck 57541523965341613 25364273089539473407 head524 = true := by
  decide +kernel

private def head525 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨525, by decide +kernel⟩

private theorem head_checked525 : eighthHeadCheck 57541523965341613 25364273089539473407 head525 = true := by
  decide +kernel

private def head526 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨526, by decide +kernel⟩

private theorem head_checked526 : eighthHeadCheck 57541523965341613 25364273089539473407 head526 = true := by
  decide +kernel

private def head527 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨527, by decide +kernel⟩

private theorem head_checked527 : eighthHeadCheck 57541523965341613 25364273089539473407 head527 = true := by
  decide +kernel

private def head528 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨528, by decide +kernel⟩

private theorem head_checked528 : eighthHeadCheck 57541523965341613 25364273089539473407 head528 = true := by
  decide +kernel

private def head529 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨529, by decide +kernel⟩

private theorem head_checked529 : eighthHeadCheck 57541523965341613 25364273089539473407 head529 = true := by
  decide +kernel

private def head530 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨530, by decide +kernel⟩

private theorem head_checked530 : eighthHeadCheck 57541523965341613 25364273089539473407 head530 = true := by
  decide +kernel

private def head531 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨531, by decide +kernel⟩

private theorem head_checked531 : eighthHeadCheck 57541523965341613 25364273089539473407 head531 = true := by
  decide +kernel

private def head532 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨532, by decide +kernel⟩

private theorem head_checked532 : eighthHeadCheck 57541523965341613 25364273089539473407 head532 = true := by
  decide +kernel

private def head533 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨533, by decide +kernel⟩

private theorem head_checked533 : eighthHeadCheck 57541523965341613 25364273089539473407 head533 = true := by
  decide +kernel

private def head534 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨534, by decide +kernel⟩

private theorem head_checked534 : eighthHeadCheck 57541523965341613 25364273089539473407 head534 = true := by
  decide +kernel

private def head535 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨535, by decide +kernel⟩

private theorem head_checked535 : eighthHeadCheck 57541523965341613 25364273089539473407 head535 = true := by
  decide +kernel

private def head536 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨536, by decide +kernel⟩

private theorem head_checked536 : eighthHeadCheck 57541523965341613 25364273089539473407 head536 = true := by
  decide +kernel

private def head537 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨537, by decide +kernel⟩

private theorem head_checked537 : eighthHeadCheck 57541523965341613 25364273089539473407 head537 = true := by
  decide +kernel

private def head538 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨538, by decide +kernel⟩

private theorem head_checked538 : eighthHeadCheck 57541523965341613 25364273089539473407 head538 = true := by
  decide +kernel

private def head539 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨539, by decide +kernel⟩

private theorem head_checked539 : eighthHeadCheck 57541523965341613 25364273089539473407 head539 = true := by
  decide +kernel

private def head540 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨540, by decide +kernel⟩

private theorem head_checked540 : eighthHeadCheck 57541523965341613 25364273089539473407 head540 = true := by
  decide +kernel

private def head541 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨541, by decide +kernel⟩

private theorem head_checked541 : eighthHeadCheck 57541523965341613 25364273089539473407 head541 = true := by
  decide +kernel

private def head542 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨542, by decide +kernel⟩

private theorem head_checked542 : eighthHeadCheck 57541523965341613 25364273089539473407 head542 = true := by
  decide +kernel

theorem firstNear_suffix_slice_055 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 524).take 19).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked524
  · exact head_checked525
  · exact head_checked526
  · exact head_checked527
  · exact head_checked528
  · exact head_checked529
  · exact head_checked530
  · exact head_checked531
  · exact head_checked532
  · exact head_checked533
  · exact head_checked534
  · exact head_checked535
  · exact head_checked536
  · exact head_checked537
  · exact head_checked538
  · exact head_checked539
  · exact head_checked540
  · exact head_checked541
  · exact head_checked542

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
