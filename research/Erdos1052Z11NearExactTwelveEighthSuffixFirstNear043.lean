import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head384 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨384, by decide +kernel⟩

private theorem head_checked384 : eighthHeadCheck 57541523965341613 25364273089539473407 head384 = true := by
  decide +kernel

private def head385 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨385, by decide +kernel⟩

private theorem head_checked385 : eighthHeadCheck 57541523965341613 25364273089539473407 head385 = true := by
  decide +kernel

private def head386 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨386, by decide +kernel⟩

private theorem head_checked386 : eighthHeadCheck 57541523965341613 25364273089539473407 head386 = true := by
  decide +kernel

private def head387 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨387, by decide +kernel⟩

private theorem head_checked387 : eighthHeadCheck 57541523965341613 25364273089539473407 head387 = true := by
  decide +kernel

private def head388 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨388, by decide +kernel⟩

private theorem head_checked388 : eighthHeadCheck 57541523965341613 25364273089539473407 head388 = true := by
  decide +kernel

private def head389 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨389, by decide +kernel⟩

private theorem head_checked389 : eighthHeadCheck 57541523965341613 25364273089539473407 head389 = true := by
  decide +kernel

private def head390 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨390, by decide +kernel⟩

private theorem head_checked390 : eighthHeadCheck 57541523965341613 25364273089539473407 head390 = true := by
  decide +kernel

private def head391 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨391, by decide +kernel⟩

private theorem head_checked391 : eighthHeadCheck 57541523965341613 25364273089539473407 head391 = true := by
  decide +kernel

private def head392 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨392, by decide +kernel⟩

private theorem head_checked392 : eighthHeadCheck 57541523965341613 25364273089539473407 head392 = true := by
  decide +kernel

private def head393 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨393, by decide +kernel⟩

private theorem head_checked393 : eighthHeadCheck 57541523965341613 25364273089539473407 head393 = true := by
  decide +kernel

private def head394 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨394, by decide +kernel⟩

private theorem head_checked394 : eighthHeadCheck 57541523965341613 25364273089539473407 head394 = true := by
  decide +kernel

private def head395 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨395, by decide +kernel⟩

private theorem head_checked395 : eighthHeadCheck 57541523965341613 25364273089539473407 head395 = true := by
  decide +kernel

private def head396 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨396, by decide +kernel⟩

private theorem head_checked396 : eighthHeadCheck 57541523965341613 25364273089539473407 head396 = true := by
  decide +kernel

private def head397 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨397, by decide +kernel⟩

private theorem head_checked397 : eighthHeadCheck 57541523965341613 25364273089539473407 head397 = true := by
  decide +kernel

private def head398 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨398, by decide +kernel⟩

private theorem head_checked398 : eighthHeadCheck 57541523965341613 25364273089539473407 head398 = true := by
  decide +kernel

theorem firstNear_suffix_slice_043 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 384).take 15).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked384
  · exact head_checked385
  · exact head_checked386
  · exact head_checked387
  · exact head_checked388
  · exact head_checked389
  · exact head_checked390
  · exact head_checked391
  · exact head_checked392
  · exact head_checked393
  · exact head_checked394
  · exact head_checked395
  · exact head_checked396
  · exact head_checked397
  · exact head_checked398

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
