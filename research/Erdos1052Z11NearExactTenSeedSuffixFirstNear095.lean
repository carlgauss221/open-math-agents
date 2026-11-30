import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow515 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨515, by decide +kernel⟩

private theorem seedRow515_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow515 = true := by
  decide +kernel

private def seedRow516 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨516, by decide +kernel⟩

private theorem seedRow516_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow516 = true := by
  decide +kernel

private def seedRow517 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨517, by decide +kernel⟩

private theorem seedRow517_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow517 = true := by
  decide +kernel

private def seedRow518 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨518, by decide +kernel⟩

private theorem seedRow518_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow518 = true := by
  decide +kernel

private def seedRow519 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨519, by decide +kernel⟩

private theorem seedRow519_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow519 = true := by
  decide +kernel

private def seedRow520 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨520, by decide +kernel⟩

private theorem seedRow520_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow520 = true := by
  decide +kernel

private def seedRow521 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨521, by decide +kernel⟩

private theorem seedRow521_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow521 = true := by
  decide +kernel

private def seedRow522 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨522, by decide +kernel⟩

private theorem seedRow522_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow522 = true := by
  decide +kernel

private def seedRow523 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨523, by decide +kernel⟩

private theorem seedRow523_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow523 = true := by
  decide +kernel

private def seedRow524 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨524, by decide +kernel⟩

private theorem seedRow524_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow524 = true := by
  decide +kernel

private def seedRow525 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨525, by decide +kernel⟩

private theorem seedRow525_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow525 = true := by
  decide +kernel

private def seedRow526 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨526, by decide +kernel⟩

private theorem seedRow526_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow526 = true := by
  decide +kernel

private def seedRow527 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨527, by decide +kernel⟩

private theorem seedRow527_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow527 = true := by
  decide +kernel

private def seedRow528 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨528, by decide +kernel⟩

private theorem seedRow528_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow528 = true := by
  decide +kernel

private def seedRow529 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨529, by decide +kernel⟩

private theorem seedRow529_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow529 = true := by
  decide +kernel

theorem firstNear_suffix_slice_095 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 515).take 15).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow515_checked
  · exact seedRow516_checked
  · exact seedRow517_checked
  · exact seedRow518_checked
  · exact seedRow519_checked
  · exact seedRow520_checked
  · exact seedRow521_checked
  · exact seedRow522_checked
  · exact seedRow523_checked
  · exact seedRow524_checked
  · exact seedRow525_checked
  · exact seedRow526_checked
  · exact seedRow527_checked
  · exact seedRow528_checked
  · exact seedRow529_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
