import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow444 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨444, by decide +kernel⟩

private theorem seedRow444_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow444 = true := by
  decide +kernel

private def seedRow445 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨445, by decide +kernel⟩

private theorem seedRow445_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow445 = true := by
  decide +kernel

private def seedRow446 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨446, by decide +kernel⟩

private theorem seedRow446_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow446 = true := by
  decide +kernel

private def seedRow447 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨447, by decide +kernel⟩

private theorem seedRow447_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow447 = true := by
  decide +kernel

private def seedRow448 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨448, by decide +kernel⟩

private theorem seedRow448_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow448 = true := by
  decide +kernel

private def seedRow449 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨449, by decide +kernel⟩

private theorem seedRow449_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow449 = true := by
  decide +kernel

private def seedRow450 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨450, by decide +kernel⟩

private theorem seedRow450_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow450 = true := by
  decide +kernel

private def seedRow451 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨451, by decide +kernel⟩

private theorem seedRow451_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow451 = true := by
  decide +kernel

private def seedRow452 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨452, by decide +kernel⟩

private theorem seedRow452_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow452 = true := by
  decide +kernel

private def seedRow453 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨453, by decide +kernel⟩

private theorem seedRow453_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow453 = true := by
  decide +kernel

private def seedRow454 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨454, by decide +kernel⟩

private theorem seedRow454_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow454 = true := by
  decide +kernel

private def seedRow455 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨455, by decide +kernel⟩

private theorem seedRow455_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow455 = true := by
  decide +kernel

private def seedRow456 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨456, by decide +kernel⟩

private theorem seedRow456_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow456 = true := by
  decide +kernel

private def seedRow457 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨457, by decide +kernel⟩

private theorem seedRow457_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow457 = true := by
  decide +kernel

private def seedRow458 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨458, by decide +kernel⟩

private theorem seedRow458_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow458 = true := by
  decide +kernel

private def seedRow459 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨459, by decide +kernel⟩

private theorem seedRow459_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow459 = true := by
  decide +kernel

private def seedRow460 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨460, by decide +kernel⟩

private theorem seedRow460_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow460 = true := by
  decide +kernel

private def seedRow461 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨461, by decide +kernel⟩

private theorem seedRow461_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow461 = true := by
  decide +kernel

theorem firstNear_suffix_slice_087 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 444).take 18).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow444_checked
  · exact seedRow445_checked
  · exact seedRow446_checked
  · exact seedRow447_checked
  · exact seedRow448_checked
  · exact seedRow449_checked
  · exact seedRow450_checked
  · exact seedRow451_checked
  · exact seedRow452_checked
  · exact seedRow453_checked
  · exact seedRow454_checked
  · exact seedRow455_checked
  · exact seedRow456_checked
  · exact seedRow457_checked
  · exact seedRow458_checked
  · exact seedRow459_checked
  · exact seedRow460_checked
  · exact seedRow461_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
