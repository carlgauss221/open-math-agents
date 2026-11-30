import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow382 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨382, by decide +kernel⟩

private theorem seedRow382_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow382 = true := by
  decide +kernel

private def seedRow383 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨383, by decide +kernel⟩

private theorem seedRow383_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow383 = true := by
  decide +kernel

private def seedRow384 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨384, by decide +kernel⟩

private theorem seedRow384_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow384 = true := by
  decide +kernel

private def seedRow385 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨385, by decide +kernel⟩

private theorem seedRow385_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow385 = true := by
  decide +kernel

private def seedRow386 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨386, by decide +kernel⟩

private theorem seedRow386_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow386 = true := by
  decide +kernel

private def seedRow387 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨387, by decide +kernel⟩

private theorem seedRow387_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow387 = true := by
  decide +kernel

private def seedRow388 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨388, by decide +kernel⟩

private theorem seedRow388_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow388 = true := by
  decide +kernel

private def seedRow389 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨389, by decide +kernel⟩

private theorem seedRow389_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow389 = true := by
  decide +kernel

private def seedRow390 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨390, by decide +kernel⟩

private theorem seedRow390_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow390 = true := by
  decide +kernel

private def seedRow391 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨391, by decide +kernel⟩

private theorem seedRow391_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow391 = true := by
  decide +kernel

private def seedRow392 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨392, by decide +kernel⟩

private theorem seedRow392_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow392 = true := by
  decide +kernel

theorem firstNear_suffix_slice_078 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 382).take 11).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow382_checked
  · exact seedRow383_checked
  · exact seedRow384_checked
  · exact seedRow385_checked
  · exact seedRow386_checked
  · exact seedRow387_checked
  · exact seedRow388_checked
  · exact seedRow389_checked
  · exact seedRow390_checked
  · exact seedRow391_checked
  · exact seedRow392_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
