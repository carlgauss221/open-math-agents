import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow185 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨185, by decide +kernel⟩

private theorem seedRow185_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow185 = true := by
  decide +kernel

private def seedRow186 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨186, by decide +kernel⟩

private theorem seedRow186_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow186 = true := by
  decide +kernel

private def seedRow187 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨187, by decide +kernel⟩

private theorem seedRow187_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow187 = true := by
  decide +kernel

private def seedRow188 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨188, by decide +kernel⟩

private theorem seedRow188_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow188 = true := by
  decide +kernel

private def seedRow189 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨189, by decide +kernel⟩

private theorem seedRow189_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow189 = true := by
  decide +kernel

private def seedRow190 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨190, by decide +kernel⟩

private theorem seedRow190_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow190 = true := by
  decide +kernel

private def seedRow191 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨191, by decide +kernel⟩

private theorem seedRow191_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow191 = true := by
  decide +kernel

private def seedRow192 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨192, by decide +kernel⟩

private theorem seedRow192_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow192 = true := by
  decide +kernel

private def seedRow193 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨193, by decide +kernel⟩

private theorem seedRow193_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow193 = true := by
  decide +kernel

private def seedRow194 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨194, by decide +kernel⟩

private theorem seedRow194_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow194 = true := by
  decide +kernel

private def seedRow195 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨195, by decide +kernel⟩

private theorem seedRow195_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow195 = true := by
  decide +kernel

private def seedRow196 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨196, by decide +kernel⟩

private theorem seedRow196_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow196 = true := by
  decide +kernel

private def seedRow197 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨197, by decide +kernel⟩

private theorem seedRow197_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow197 = true := by
  decide +kernel

private def seedRow198 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨198, by decide +kernel⟩

private theorem seedRow198_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow198 = true := by
  decide +kernel

private def seedRow199 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨199, by decide +kernel⟩

private theorem seedRow199_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow199 = true := by
  decide +kernel

private def seedRow200 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨200, by decide +kernel⟩

private theorem seedRow200_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow200 = true := by
  decide +kernel

private def seedRow201 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨201, by decide +kernel⟩

private theorem seedRow201_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow201 = true := by
  decide +kernel

private def seedRow202 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨202, by decide +kernel⟩

private theorem seedRow202_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow202 = true := by
  decide +kernel

private def seedRow203 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨203, by decide +kernel⟩

private theorem seedRow203_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow203 = true := by
  decide +kernel

theorem secondNear_suffix_slice_029 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 185).take 19).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow185_checked
  · exact seedRow186_checked
  · exact seedRow187_checked
  · exact seedRow188_checked
  · exact seedRow189_checked
  · exact seedRow190_checked
  · exact seedRow191_checked
  · exact seedRow192_checked
  · exact seedRow193_checked
  · exact seedRow194_checked
  · exact seedRow195_checked
  · exact seedRow196_checked
  · exact seedRow197_checked
  · exact seedRow198_checked
  · exact seedRow199_checked
  · exact seedRow200_checked
  · exact seedRow201_checked
  · exact seedRow202_checked
  · exact seedRow203_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
