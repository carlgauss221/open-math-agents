import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow506 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨506, by decide +kernel⟩

private theorem seedRow506_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow506 = true := by
  decide +kernel

private def seedRow507 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨507, by decide +kernel⟩

private theorem seedRow507_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow507 = true := by
  decide +kernel

private def seedRow508 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨508, by decide +kernel⟩

private theorem seedRow508_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow508 = true := by
  decide +kernel

private def seedRow509 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨509, by decide +kernel⟩

private theorem seedRow509_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow509 = true := by
  decide +kernel

private def seedRow510 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨510, by decide +kernel⟩

private theorem seedRow510_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow510 = true := by
  decide +kernel

private def seedRow511 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨511, by decide +kernel⟩

private theorem seedRow511_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow511 = true := by
  decide +kernel

private def seedRow512 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨512, by decide +kernel⟩

private theorem seedRow512_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow512 = true := by
  decide +kernel

private def seedRow513 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨513, by decide +kernel⟩

private theorem seedRow513_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow513 = true := by
  decide +kernel

private def seedRow514 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨514, by decide +kernel⟩

private theorem seedRow514_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow514 = true := by
  decide +kernel

theorem firstNear_suffix_slice_094 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 506).take 9).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow506_checked
  · exact seedRow507_checked
  · exact seedRow508_checked
  · exact seedRow509_checked
  · exact seedRow510_checked
  · exact seedRow511_checked
  · exact seedRow512_checked
  · exact seedRow513_checked
  · exact seedRow514_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
