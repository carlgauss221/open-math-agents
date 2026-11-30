import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow171 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨171, by decide +kernel⟩

private theorem seedRow171_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow171 = true := by
  decide +kernel

private def seedRow172 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨172, by decide +kernel⟩

private theorem seedRow172_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow172 = true := by
  decide +kernel

private def seedRow173 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨173, by decide +kernel⟩

private theorem seedRow173_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow173 = true := by
  decide +kernel

private def seedRow174 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨174, by decide +kernel⟩

private theorem seedRow174_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow174 = true := by
  decide +kernel

private def seedRow175 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨175, by decide +kernel⟩

private theorem seedRow175_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow175 = true := by
  decide +kernel

private def seedRow176 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨176, by decide +kernel⟩

private theorem seedRow176_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow176 = true := by
  decide +kernel

private def seedRow177 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨177, by decide +kernel⟩

private theorem seedRow177_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow177 = true := by
  decide +kernel

private def seedRow178 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨178, by decide +kernel⟩

private theorem seedRow178_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow178 = true := by
  decide +kernel

private def seedRow179 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨179, by decide +kernel⟩

private theorem seedRow179_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow179 = true := by
  decide +kernel

private def seedRow180 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨180, by decide +kernel⟩

private theorem seedRow180_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow180 = true := by
  decide +kernel

private def seedRow181 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨181, by decide +kernel⟩

private theorem seedRow181_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow181 = true := by
  decide +kernel

private def seedRow182 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨182, by decide +kernel⟩

private theorem seedRow182_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow182 = true := by
  decide +kernel

private def seedRow183 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨183, by decide +kernel⟩

private theorem seedRow183_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow183 = true := by
  decide +kernel

private def seedRow184 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨184, by decide +kernel⟩

private theorem seedRow184_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow184 = true := by
  decide +kernel

theorem secondNear_suffix_slice_028 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 171).take 14).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow171_checked
  · exact seedRow172_checked
  · exact seedRow173_checked
  · exact seedRow174_checked
  · exact seedRow175_checked
  · exact seedRow176_checked
  · exact seedRow177_checked
  · exact seedRow178_checked
  · exact seedRow179_checked
  · exact seedRow180_checked
  · exact seedRow181_checked
  · exact seedRow182_checked
  · exact seedRow183_checked
  · exact seedRow184_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
