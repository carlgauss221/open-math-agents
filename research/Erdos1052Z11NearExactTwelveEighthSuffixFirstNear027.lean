import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head236 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨236, by decide +kernel⟩

private theorem head_checked236 : eighthHeadCheck 57541523965341613 25364273089539473407 head236 = true := by
  decide +kernel

private def head237 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨237, by decide +kernel⟩

private theorem head_checked237 : eighthHeadCheck 57541523965341613 25364273089539473407 head237 = true := by
  decide +kernel

private def head238 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨238, by decide +kernel⟩

private theorem head_checked238 : eighthHeadCheck 57541523965341613 25364273089539473407 head238 = true := by
  decide +kernel

private def head239 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨239, by decide +kernel⟩

private theorem head_checked239 : eighthHeadCheck 57541523965341613 25364273089539473407 head239 = true := by
  decide +kernel

private def head240 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨240, by decide +kernel⟩

private theorem head_checked240 : eighthHeadCheck 57541523965341613 25364273089539473407 head240 = true := by
  decide +kernel

private def head241 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨241, by decide +kernel⟩

private theorem head_checked241 : eighthHeadCheck 57541523965341613 25364273089539473407 head241 = true := by
  decide +kernel

private def head242 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨242, by decide +kernel⟩

private theorem head_checked242 : eighthHeadCheck 57541523965341613 25364273089539473407 head242 = true := by
  decide +kernel

private def head243 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨243, by decide +kernel⟩

private theorem head_checked243 : eighthHeadCheck 57541523965341613 25364273089539473407 head243 = true := by
  decide +kernel

private def head244 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨244, by decide +kernel⟩

private theorem head_checked244 : eighthHeadCheck 57541523965341613 25364273089539473407 head244 = true := by
  decide +kernel

private def head245 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨245, by decide +kernel⟩

private theorem head_checked245 : eighthHeadCheck 57541523965341613 25364273089539473407 head245 = true := by
  decide +kernel

theorem firstNear_suffix_slice_027 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 236).take 10).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked236
  · exact head_checked237
  · exact head_checked238
  · exact head_checked239
  · exact head_checked240
  · exact head_checked241
  · exact head_checked242
  · exact head_checked243
  · exact head_checked244
  · exact head_checked245

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
