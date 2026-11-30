import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head423 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨423, by decide +kernel⟩

private theorem head_checked423 : eighthHeadCheck 57541523965341613 25364273089539473407 head423 = true := by
  decide +kernel

private def head424 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨424, by decide +kernel⟩

private theorem head_checked424 : eighthHeadCheck 57541523965341613 25364273089539473407 head424 = true := by
  decide +kernel

private def head425 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨425, by decide +kernel⟩

private theorem head_checked425 : eighthHeadCheck 57541523965341613 25364273089539473407 head425 = true := by
  decide +kernel

private def head426 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨426, by decide +kernel⟩

private theorem head_checked426 : eighthHeadCheck 57541523965341613 25364273089539473407 head426 = true := by
  decide +kernel

private def head427 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨427, by decide +kernel⟩

private theorem head_checked427 : eighthHeadCheck 57541523965341613 25364273089539473407 head427 = true := by
  decide +kernel

private def head428 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨428, by decide +kernel⟩

private theorem head_checked428 : eighthHeadCheck 57541523965341613 25364273089539473407 head428 = true := by
  decide +kernel

private def head429 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨429, by decide +kernel⟩

private theorem head_checked429 : eighthHeadCheck 57541523965341613 25364273089539473407 head429 = true := by
  decide +kernel

private def head430 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨430, by decide +kernel⟩

private theorem head_checked430 : eighthHeadCheck 57541523965341613 25364273089539473407 head430 = true := by
  decide +kernel

private def head431 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨431, by decide +kernel⟩

private theorem head_checked431 : eighthHeadCheck 57541523965341613 25364273089539473407 head431 = true := by
  decide +kernel

private def head432 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨432, by decide +kernel⟩

private theorem head_checked432 : eighthHeadCheck 57541523965341613 25364273089539473407 head432 = true := by
  decide +kernel

private def head433 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨433, by decide +kernel⟩

private theorem head_checked433 : eighthHeadCheck 57541523965341613 25364273089539473407 head433 = true := by
  decide +kernel

private def head434 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨434, by decide +kernel⟩

private theorem head_checked434 : eighthHeadCheck 57541523965341613 25364273089539473407 head434 = true := by
  decide +kernel

private def head435 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨435, by decide +kernel⟩

private theorem head_checked435 : eighthHeadCheck 57541523965341613 25364273089539473407 head435 = true := by
  decide +kernel

theorem firstNear_suffix_slice_047 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 423).take 13).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked423
  · exact head_checked424
  · exact head_checked425
  · exact head_checked426
  · exact head_checked427
  · exact head_checked428
  · exact head_checked429
  · exact head_checked430
  · exact head_checked431
  · exact head_checked432
  · exact head_checked433
  · exact head_checked434
  · exact head_checked435

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
