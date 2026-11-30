import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head63 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨63, by decide +kernel⟩

private theorem head_checked63 : eighthHeadCheck 57541523965341613 25364273089539473407 head63 = true := by
  decide +kernel

private def head64 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨64, by decide +kernel⟩

private theorem head_checked64 : eighthHeadCheck 57541523965341613 25364273089539473407 head64 = true := by
  decide +kernel

private def head65 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨65, by decide +kernel⟩

private theorem head_checked65 : eighthHeadCheck 57541523965341613 25364273089539473407 head65 = true := by
  decide +kernel

private def head66 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨66, by decide +kernel⟩

private theorem head_checked66 : eighthHeadCheck 57541523965341613 25364273089539473407 head66 = true := by
  decide +kernel

private def head67 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨67, by decide +kernel⟩

private theorem head_checked67 : eighthHeadCheck 57541523965341613 25364273089539473407 head67 = true := by
  decide +kernel

private def head68 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨68, by decide +kernel⟩

private theorem head_checked68 : eighthHeadCheck 57541523965341613 25364273089539473407 head68 = true := by
  decide +kernel

private def head69 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨69, by decide +kernel⟩

private theorem head_checked69 : eighthHeadCheck 57541523965341613 25364273089539473407 head69 = true := by
  decide +kernel

private def head70 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨70, by decide +kernel⟩

private theorem head_checked70 : eighthHeadCheck 57541523965341613 25364273089539473407 head70 = true := by
  decide +kernel

private def head71 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨71, by decide +kernel⟩

private theorem head_checked71 : eighthHeadCheck 57541523965341613 25364273089539473407 head71 = true := by
  decide +kernel

private def head72 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨72, by decide +kernel⟩

private theorem head_checked72 : eighthHeadCheck 57541523965341613 25364273089539473407 head72 = true := by
  decide +kernel

theorem firstNear_suffix_slice_007 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 63).take 10).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked63
  · exact head_checked64
  · exact head_checked65
  · exact head_checked66
  · exact head_checked67
  · exact head_checked68
  · exact head_checked69
  · exact head_checked70
  · exact head_checked71
  · exact head_checked72

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
