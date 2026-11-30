import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow367 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨367, by decide +kernel⟩

private theorem seedRow367_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow367 = true := by
  decide +kernel

private def seedRow368 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨368, by decide +kernel⟩

private theorem seedRow368_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow368 = true := by
  decide +kernel

private def seedRow369 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨369, by decide +kernel⟩

private theorem seedRow369_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow369 = true := by
  decide +kernel

private def seedRow370 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨370, by decide +kernel⟩

private theorem seedRow370_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow370 = true := by
  decide +kernel

private def seedRow371 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨371, by decide +kernel⟩

private theorem seedRow371_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow371 = true := by
  decide +kernel

private def seedRow372 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨372, by decide +kernel⟩

private theorem seedRow372_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow372 = true := by
  decide +kernel

private def seedRow373 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨373, by decide +kernel⟩

private theorem seedRow373_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow373 = true := by
  decide +kernel

private def seedRow374 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨374, by decide +kernel⟩

private theorem seedRow374_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow374 = true := by
  decide +kernel

private def seedRow375 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨375, by decide +kernel⟩

private theorem seedRow375_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow375 = true := by
  decide +kernel

private def seedRow376 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨376, by decide +kernel⟩

private theorem seedRow376_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow376 = true := by
  decide +kernel

private def seedRow377 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨377, by decide +kernel⟩

private theorem seedRow377_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow377 = true := by
  decide +kernel

private def seedRow378 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨378, by decide +kernel⟩

private theorem seedRow378_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow378 = true := by
  decide +kernel

private def seedRow379 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨379, by decide +kernel⟩

private theorem seedRow379_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow379 = true := by
  decide +kernel

private def seedRow380 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨380, by decide +kernel⟩

private theorem seedRow380_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow380 = true := by
  decide +kernel

private def seedRow381 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨381, by decide +kernel⟩

private theorem seedRow381_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow381 = true := by
  decide +kernel

private def seedRow382 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨382, by decide +kernel⟩

private theorem seedRow382_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow382 = true := by
  decide +kernel

theorem secondNear_suffix_slice_052 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 367).take 16).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow367_checked
  · exact seedRow368_checked
  · exact seedRow369_checked
  · exact seedRow370_checked
  · exact seedRow371_checked
  · exact seedRow372_checked
  · exact seedRow373_checked
  · exact seedRow374_checked
  · exact seedRow375_checked
  · exact seedRow376_checked
  · exact seedRow377_checked
  · exact seedRow378_checked
  · exact seedRow379_checked
  · exact seedRow380_checked
  · exact seedRow381_checked
  · exact seedRow382_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
