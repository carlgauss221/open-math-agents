import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head565 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨565, by decide +kernel⟩

private theorem head_checked565 : eighthHeadCheck 57541523965341613 25364273089539473407 head565 = true := by
  decide +kernel

private def head566 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨566, by decide +kernel⟩

private theorem head_checked566 : eighthHeadCheck 57541523965341613 25364273089539473407 head566 = true := by
  decide +kernel

private def head567 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨567, by decide +kernel⟩

private theorem head_checked567 : eighthHeadCheck 57541523965341613 25364273089539473407 head567 = true := by
  decide +kernel

private def head568 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨568, by decide +kernel⟩

private theorem head_checked568 : eighthHeadCheck 57541523965341613 25364273089539473407 head568 = true := by
  decide +kernel

private def head569 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨569, by decide +kernel⟩

private theorem head_checked569 : eighthHeadCheck 57541523965341613 25364273089539473407 head569 = true := by
  decide +kernel

private def head570 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨570, by decide +kernel⟩

private theorem head_checked570 : eighthHeadCheck 57541523965341613 25364273089539473407 head570 = true := by
  decide +kernel

private def head571 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨571, by decide +kernel⟩

private theorem head_checked571 : eighthHeadCheck 57541523965341613 25364273089539473407 head571 = true := by
  decide +kernel

private def head572 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨572, by decide +kernel⟩

private theorem head_checked572 : eighthHeadCheck 57541523965341613 25364273089539473407 head572 = true := by
  decide +kernel

private def head573 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨573, by decide +kernel⟩

private theorem head_checked573 : eighthHeadCheck 57541523965341613 25364273089539473407 head573 = true := by
  decide +kernel

private def head574 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨574, by decide +kernel⟩

private theorem head_checked574 : eighthHeadCheck 57541523965341613 25364273089539473407 head574 = true := by
  decide +kernel

theorem firstNear_suffix_slice_057 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 565).take 10).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked565
  · exact head_checked566
  · exact head_checked567
  · exact head_checked568
  · exact head_checked569
  · exact head_checked570
  · exact head_checked571
  · exact head_checked572
  · exact head_checked573
  · exact head_checked574

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
