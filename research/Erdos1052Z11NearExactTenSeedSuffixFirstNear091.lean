import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow478 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨478, by decide +kernel⟩

private theorem seedRow478_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow478 = true := by
  decide +kernel

private def seedRow479 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨479, by decide +kernel⟩

private theorem seedRow479_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow479 = true := by
  decide +kernel

private def seedRow480 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨480, by decide +kernel⟩

private theorem seedRow480_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow480 = true := by
  decide +kernel

private def seedRow481 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨481, by decide +kernel⟩

private theorem seedRow481_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow481 = true := by
  decide +kernel

private def seedRow482 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨482, by decide +kernel⟩

private theorem seedRow482_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow482 = true := by
  decide +kernel

private def seedRow483 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨483, by decide +kernel⟩

private theorem seedRow483_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow483 = true := by
  decide +kernel

private def seedRow484 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨484, by decide +kernel⟩

private theorem seedRow484_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow484 = true := by
  decide +kernel

private def seedRow485 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨485, by decide +kernel⟩

private theorem seedRow485_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow485 = true := by
  decide +kernel

private def seedRow486 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨486, by decide +kernel⟩

private theorem seedRow486_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow486 = true := by
  decide +kernel

private def seedRow487 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨487, by decide +kernel⟩

private theorem seedRow487_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow487 = true := by
  decide +kernel

private def seedRow488 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨488, by decide +kernel⟩

private theorem seedRow488_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow488 = true := by
  decide +kernel

private def seedRow489 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨489, by decide +kernel⟩

private theorem seedRow489_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow489 = true := by
  decide +kernel

private def seedRow490 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨490, by decide +kernel⟩

private theorem seedRow490_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow490 = true := by
  decide +kernel

private def seedRow491 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨491, by decide +kernel⟩

private theorem seedRow491_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow491 = true := by
  decide +kernel

theorem firstNear_suffix_slice_091 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 478).take 14).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow478_checked
  · exact seedRow479_checked
  · exact seedRow480_checked
  · exact seedRow481_checked
  · exact seedRow482_checked
  · exact seedRow483_checked
  · exact seedRow484_checked
  · exact seedRow485_checked
  · exact seedRow486_checked
  · exact seedRow487_checked
  · exact seedRow488_checked
  · exact seedRow489_checked
  · exact seedRow490_checked
  · exact seedRow491_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
