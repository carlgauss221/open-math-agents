import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow530 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨530, by decide +kernel⟩

private theorem seedRow530_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow530 = true := by
  decide +kernel

private def seedRow531 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨531, by decide +kernel⟩

private theorem seedRow531_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow531 = true := by
  decide +kernel

private def seedRow532 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨532, by decide +kernel⟩

private theorem seedRow532_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow532 = true := by
  decide +kernel

private def seedRow533 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨533, by decide +kernel⟩

private theorem seedRow533_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow533 = true := by
  decide +kernel

private def seedRow534 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨534, by decide +kernel⟩

private theorem seedRow534_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow534 = true := by
  decide +kernel

private def seedRow535 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨535, by decide +kernel⟩

private theorem seedRow535_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow535 = true := by
  decide +kernel

private def seedRow536 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨536, by decide +kernel⟩

private theorem seedRow536_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow536 = true := by
  decide +kernel

private def seedRow537 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨537, by decide +kernel⟩

private theorem seedRow537_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow537 = true := by
  decide +kernel

private def seedRow538 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨538, by decide +kernel⟩

private theorem seedRow538_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow538 = true := by
  decide +kernel

private def seedRow539 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨539, by decide +kernel⟩

private theorem seedRow539_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow539 = true := by
  decide +kernel

private def seedRow540 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨540, by decide +kernel⟩

private theorem seedRow540_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow540 = true := by
  decide +kernel

private def seedRow541 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨541, by decide +kernel⟩

private theorem seedRow541_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow541 = true := by
  decide +kernel

private def seedRow542 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨542, by decide +kernel⟩

private theorem seedRow542_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow542 = true := by
  decide +kernel

private def seedRow543 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨543, by decide +kernel⟩

private theorem seedRow543_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow543 = true := by
  decide +kernel

private def seedRow544 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨544, by decide +kernel⟩

private theorem seedRow544_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow544 = true := by
  decide +kernel

theorem firstNear_suffix_slice_096 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 530).take 15).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow530_checked
  · exact seedRow531_checked
  · exact seedRow532_checked
  · exact seedRow533_checked
  · exact seedRow534_checked
  · exact seedRow535_checked
  · exact seedRow536_checked
  · exact seedRow537_checked
  · exact seedRow538_checked
  · exact seedRow539_checked
  · exact seedRow540_checked
  · exact seedRow541_checked
  · exact seedRow542_checked
  · exact seedRow543_checked
  · exact seedRow544_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
