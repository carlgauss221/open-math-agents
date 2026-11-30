import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow472 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨472, by decide +kernel⟩

private theorem seedRow472_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow472 = true := by
  decide +kernel

private def seedRow473 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨473, by decide +kernel⟩

private theorem seedRow473_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow473 = true := by
  decide +kernel

private def seedRow474 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨474, by decide +kernel⟩

private theorem seedRow474_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow474 = true := by
  decide +kernel

private def seedRow475 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨475, by decide +kernel⟩

private theorem seedRow475_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow475 = true := by
  decide +kernel

private def seedRow476 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨476, by decide +kernel⟩

private theorem seedRow476_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow476 = true := by
  decide +kernel

private def seedRow477 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨477, by decide +kernel⟩

private theorem seedRow477_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow477 = true := by
  decide +kernel

theorem firstNear_suffix_slice_090 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 472).take 6).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow472_checked
  · exact seedRow473_checked
  · exact seedRow474_checked
  · exact seedRow475_checked
  · exact seedRow476_checked
  · exact seedRow477_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
