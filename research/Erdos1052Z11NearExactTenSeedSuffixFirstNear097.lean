import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow545 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨545, by decide +kernel⟩

private theorem seedRow545_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow545 = true := by
  decide +kernel

private def seedRow546 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨546, by decide +kernel⟩

private theorem seedRow546_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow546 = true := by
  decide +kernel

private def seedRow547 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨547, by decide +kernel⟩

private theorem seedRow547_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow547 = true := by
  decide +kernel

private def seedRow548 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨548, by decide +kernel⟩

private theorem seedRow548_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow548 = true := by
  decide +kernel

private def seedRow549 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨549, by decide +kernel⟩

private theorem seedRow549_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow549 = true := by
  decide +kernel

private def seedRow550 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨550, by decide +kernel⟩

private theorem seedRow550_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow550 = true := by
  decide +kernel

private def seedRow551 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨551, by decide +kernel⟩

private theorem seedRow551_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow551 = true := by
  decide +kernel

private def seedRow552 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨552, by decide +kernel⟩

private theorem seedRow552_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow552 = true := by
  decide +kernel

private def seedRow553 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨553, by decide +kernel⟩

private theorem seedRow553_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow553 = true := by
  decide +kernel

private def seedRow554 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨554, by decide +kernel⟩

private theorem seedRow554_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow554 = true := by
  decide +kernel

private def seedRow555 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨555, by decide +kernel⟩

private theorem seedRow555_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow555 = true := by
  decide +kernel

private def seedRow556 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨556, by decide +kernel⟩

private theorem seedRow556_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow556 = true := by
  decide +kernel

private def seedRow557 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨557, by decide +kernel⟩

private theorem seedRow557_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow557 = true := by
  decide +kernel

private def seedRow558 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨558, by decide +kernel⟩

private theorem seedRow558_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow558 = true := by
  decide +kernel

private def seedRow559 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨559, by decide +kernel⟩

private theorem seedRow559_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow559 = true := by
  decide +kernel

private def seedRow560 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨560, by decide +kernel⟩

private theorem seedRow560_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow560 = true := by
  decide +kernel

private def seedRow561 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨561, by decide +kernel⟩

private theorem seedRow561_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow561 = true := by
  decide +kernel

private def seedRow562 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨562, by decide +kernel⟩

private theorem seedRow562_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow562 = true := by
  decide +kernel

theorem firstNear_suffix_slice_097 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 545).take 18).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow545_checked
  · exact seedRow546_checked
  · exact seedRow547_checked
  · exact seedRow548_checked
  · exact seedRow549_checked
  · exact seedRow550_checked
  · exact seedRow551_checked
  · exact seedRow552_checked
  · exact seedRow553_checked
  · exact seedRow554_checked
  · exact seedRow555_checked
  · exact seedRow556_checked
  · exact seedRow557_checked
  · exact seedRow558_checked
  · exact seedRow559_checked
  · exact seedRow560_checked
  · exact seedRow561_checked
  · exact seedRow562_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
