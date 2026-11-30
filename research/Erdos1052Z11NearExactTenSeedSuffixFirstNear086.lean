import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow433 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨433, by decide +kernel⟩

private theorem seedRow433_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow433 = true := by
  decide +kernel

private def seedRow434 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨434, by decide +kernel⟩

private theorem seedRow434_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow434 = true := by
  decide +kernel

private def seedRow435 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨435, by decide +kernel⟩

private theorem seedRow435_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow435 = true := by
  decide +kernel

private def seedRow436 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨436, by decide +kernel⟩

private theorem seedRow436_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow436 = true := by
  decide +kernel

private def seedRow437 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨437, by decide +kernel⟩

private theorem seedRow437_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow437 = true := by
  decide +kernel

private def seedRow438 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨438, by decide +kernel⟩

private theorem seedRow438_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow438 = true := by
  decide +kernel

private def seedRow439 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨439, by decide +kernel⟩

private theorem seedRow439_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow439 = true := by
  decide +kernel

private def seedRow440 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨440, by decide +kernel⟩

private theorem seedRow440_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow440 = true := by
  decide +kernel

private def seedRow441 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨441, by decide +kernel⟩

private theorem seedRow441_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow441 = true := by
  decide +kernel

private def seedRow442 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨442, by decide +kernel⟩

private theorem seedRow442_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow442 = true := by
  decide +kernel

private def seedRow443 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨443, by decide +kernel⟩

private theorem seedRow443_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow443 = true := by
  decide +kernel

theorem firstNear_suffix_slice_086 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 433).take 11).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow433_checked
  · exact seedRow434_checked
  · exact seedRow435_checked
  · exact seedRow436_checked
  · exact seedRow437_checked
  · exact seedRow438_checked
  · exact seedRow439_checked
  · exact seedRow440_checked
  · exact seedRow441_checked
  · exact seedRow442_checked
  · exact seedRow443_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
