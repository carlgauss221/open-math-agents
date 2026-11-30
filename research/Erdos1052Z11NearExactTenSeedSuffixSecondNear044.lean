import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow293 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨293, by decide +kernel⟩

private theorem seedRow293_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow293 = true := by
  decide +kernel

private def seedRow294 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨294, by decide +kernel⟩

private theorem seedRow294_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow294 = true := by
  decide +kernel

private def seedRow295 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨295, by decide +kernel⟩

private theorem seedRow295_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow295 = true := by
  decide +kernel

private def seedRow296 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨296, by decide +kernel⟩

private theorem seedRow296_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow296 = true := by
  decide +kernel

private def seedRow297 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨297, by decide +kernel⟩

private theorem seedRow297_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow297 = true := by
  decide +kernel

private def seedRow298 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨298, by decide +kernel⟩

private theorem seedRow298_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow298 = true := by
  decide +kernel

private def seedRow299 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨299, by decide +kernel⟩

private theorem seedRow299_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow299 = true := by
  decide +kernel

private def seedRow300 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨300, by decide +kernel⟩

private theorem seedRow300_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow300 = true := by
  decide +kernel

private def seedRow301 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨301, by decide +kernel⟩

private theorem seedRow301_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow301 = true := by
  decide +kernel

private def seedRow302 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨302, by decide +kernel⟩

private theorem seedRow302_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow302 = true := by
  decide +kernel

private def seedRow303 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨303, by decide +kernel⟩

private theorem seedRow303_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow303 = true := by
  decide +kernel

theorem secondNear_suffix_slice_044 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 293).take 11).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow293_checked
  · exact seedRow294_checked
  · exact seedRow295_checked
  · exact seedRow296_checked
  · exact seedRow297_checked
  · exact seedRow298_checked
  · exact seedRow299_checked
  · exact seedRow300_checked
  · exact seedRow301_checked
  · exact seedRow302_checked
  · exact seedRow303_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
