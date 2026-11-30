import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow563 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨563, by decide +kernel⟩

private theorem seedRow563_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow563 = true := by
  decide +kernel

private def seedRow564 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨564, by decide +kernel⟩

private theorem seedRow564_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow564 = true := by
  decide +kernel

private def seedRow565 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨565, by decide +kernel⟩

private theorem seedRow565_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow565 = true := by
  decide +kernel

private def seedRow566 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨566, by decide +kernel⟩

private theorem seedRow566_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow566 = true := by
  decide +kernel

private def seedRow567 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨567, by decide +kernel⟩

private theorem seedRow567_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow567 = true := by
  decide +kernel

private def seedRow568 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨568, by decide +kernel⟩

private theorem seedRow568_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow568 = true := by
  decide +kernel

private def seedRow569 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨569, by decide +kernel⟩

private theorem seedRow569_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow569 = true := by
  decide +kernel

private def seedRow570 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨570, by decide +kernel⟩

private theorem seedRow570_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow570 = true := by
  decide +kernel

private def seedRow571 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨571, by decide +kernel⟩

private theorem seedRow571_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow571 = true := by
  decide +kernel

private def seedRow572 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨572, by decide +kernel⟩

private theorem seedRow572_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow572 = true := by
  decide +kernel

private def seedRow573 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨573, by decide +kernel⟩

private theorem seedRow573_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow573 = true := by
  decide +kernel

private def seedRow574 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨574, by decide +kernel⟩

private theorem seedRow574_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow574 = true := by
  decide +kernel

theorem firstNear_suffix_slice_098 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 563).take 12).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow563_checked
  · exact seedRow564_checked
  · exact seedRow565_checked
  · exact seedRow566_checked
  · exact seedRow567_checked
  · exact seedRow568_checked
  · exact seedRow569_checked
  · exact seedRow570_checked
  · exact seedRow571_checked
  · exact seedRow572_checked
  · exact seedRow573_checked
  · exact seedRow574_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
