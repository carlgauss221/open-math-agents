import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow344 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨344, by decide +kernel⟩

private theorem seedRow344_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow344 = true := by
  decide +kernel

private def seedRow345 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨345, by decide +kernel⟩

private theorem seedRow345_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow345 = true := by
  decide +kernel

private def seedRow346 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨346, by decide +kernel⟩

private theorem seedRow346_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow346 = true := by
  decide +kernel

private def seedRow347 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨347, by decide +kernel⟩

private theorem seedRow347_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow347 = true := by
  decide +kernel

private def seedRow348 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨348, by decide +kernel⟩

private theorem seedRow348_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow348 = true := by
  decide +kernel

private def seedRow349 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨349, by decide +kernel⟩

private theorem seedRow349_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow349 = true := by
  decide +kernel

private def seedRow350 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨350, by decide +kernel⟩

private theorem seedRow350_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow350 = true := by
  decide +kernel

private def seedRow351 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨351, by decide +kernel⟩

private theorem seedRow351_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow351 = true := by
  decide +kernel

private def seedRow352 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨352, by decide +kernel⟩

private theorem seedRow352_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow352 = true := by
  decide +kernel

private def seedRow353 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨353, by decide +kernel⟩

private theorem seedRow353_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow353 = true := by
  decide +kernel

private def seedRow354 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨354, by decide +kernel⟩

private theorem seedRow354_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow354 = true := by
  decide +kernel

private def seedRow355 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨355, by decide +kernel⟩

private theorem seedRow355_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow355 = true := by
  decide +kernel

private def seedRow356 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨356, by decide +kernel⟩

private theorem seedRow356_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow356 = true := by
  decide +kernel

private def seedRow357 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨357, by decide +kernel⟩

private theorem seedRow357_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow357 = true := by
  decide +kernel

private def seedRow358 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨358, by decide +kernel⟩

private theorem seedRow358_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow358 = true := by
  decide +kernel

theorem secondNear_suffix_slice_050 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 344).take 15).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow344_checked
  · exact seedRow345_checked
  · exact seedRow346_checked
  · exact seedRow347_checked
  · exact seedRow348_checked
  · exact seedRow349_checked
  · exact seedRow350_checked
  · exact seedRow351_checked
  · exact seedRow352_checked
  · exact seedRow353_checked
  · exact seedRow354_checked
  · exact seedRow355_checked
  · exact seedRow356_checked
  · exact seedRow357_checked
  · exact seedRow358_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
