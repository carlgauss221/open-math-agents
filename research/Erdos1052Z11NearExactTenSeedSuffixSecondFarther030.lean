import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow174 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨174, by decide +kernel⟩

private theorem seedRow174_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow174 = true := by
  decide +kernel

private def seedRow175 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨175, by decide +kernel⟩

private theorem seedRow175_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow175 = true := by
  decide +kernel

private def seedRow176 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨176, by decide +kernel⟩

private theorem seedRow176_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow176 = true := by
  decide +kernel

private def seedRow177 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨177, by decide +kernel⟩

private theorem seedRow177_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow177 = true := by
  decide +kernel

private def seedRow178 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨178, by decide +kernel⟩

private theorem seedRow178_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow178 = true := by
  decide +kernel

private def seedRow179 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨179, by decide +kernel⟩

private theorem seedRow179_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow179 = true := by
  decide +kernel

private def seedRow180 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨180, by decide +kernel⟩

private theorem seedRow180_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow180 = true := by
  decide +kernel

private def seedRow181 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨181, by decide +kernel⟩

private theorem seedRow181_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow181 = true := by
  decide +kernel

private def seedRow182 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨182, by decide +kernel⟩

private theorem seedRow182_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow182 = true := by
  decide +kernel

private def seedRow183 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨183, by decide +kernel⟩

private theorem seedRow183_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow183 = true := by
  decide +kernel

private def seedRow184 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨184, by decide +kernel⟩

private theorem seedRow184_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow184 = true := by
  decide +kernel

private def seedRow185 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨185, by decide +kernel⟩

private theorem seedRow185_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow185 = true := by
  decide +kernel

private def seedRow186 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨186, by decide +kernel⟩

private theorem seedRow186_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow186 = true := by
  decide +kernel

private def seedRow187 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨187, by decide +kernel⟩

private theorem seedRow187_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow187 = true := by
  decide +kernel

private def seedRow188 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨188, by decide +kernel⟩

private theorem seedRow188_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow188 = true := by
  decide +kernel

private def seedRow189 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨189, by decide +kernel⟩

private theorem seedRow189_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow189 = true := by
  decide +kernel

private def seedRow190 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨190, by decide +kernel⟩

private theorem seedRow190_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow190 = true := by
  decide +kernel

theorem secondFarther_suffix_slice_030 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 174).take 17).all (fullHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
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
  · exact seedRow185_checked
  · exact seedRow186_checked
  · exact seedRow187_checked
  · exact seedRow188_checked
  · exact seedRow189_checked
  · exact seedRow190_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
