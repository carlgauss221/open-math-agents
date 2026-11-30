import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow223 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨223, by decide +kernel⟩

private theorem seedRow223_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow223 = true := by
  decide +kernel

private def seedRow224 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨224, by decide +kernel⟩

private theorem seedRow224_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow224 = true := by
  decide +kernel

private def seedRow225 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨225, by decide +kernel⟩

private theorem seedRow225_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow225 = true := by
  decide +kernel

private def seedRow226 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨226, by decide +kernel⟩

private theorem seedRow226_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow226 = true := by
  decide +kernel

private def seedRow227 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨227, by decide +kernel⟩

private theorem seedRow227_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow227 = true := by
  decide +kernel

private def seedRow228 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨228, by decide +kernel⟩

private theorem seedRow228_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow228 = true := by
  decide +kernel

private def seedRow229 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨229, by decide +kernel⟩

private theorem seedRow229_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow229 = true := by
  decide +kernel

private def seedRow230 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨230, by decide +kernel⟩

private theorem seedRow230_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow230 = true := by
  decide +kernel

private def seedRow231 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨231, by decide +kernel⟩

private theorem seedRow231_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow231 = true := by
  decide +kernel

private def seedRow232 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨232, by decide +kernel⟩

private theorem seedRow232_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow232 = true := by
  decide +kernel

theorem firstNear_suffix_slice_049 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 223).take 10).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow223_checked
  · exact seedRow224_checked
  · exact seedRow225_checked
  · exact seedRow226_checked
  · exact seedRow227_checked
  · exact seedRow228_checked
  · exact seedRow229_checked
  · exact seedRow230_checked
  · exact seedRow231_checked
  · exact seedRow232_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
