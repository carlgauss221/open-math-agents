import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow167 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨167, by decide +kernel⟩

private theorem seedRow167_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow167 = true := by
  decide +kernel

private def seedRow168 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨168, by decide +kernel⟩

private theorem seedRow168_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow168 = true := by
  decide +kernel

private def seedRow169 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨169, by decide +kernel⟩

private theorem seedRow169_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow169 = true := by
  decide +kernel

private def seedRow170 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨170, by decide +kernel⟩

private theorem seedRow170_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow170 = true := by
  decide +kernel

private def seedRow171 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨171, by decide +kernel⟩

private theorem seedRow171_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow171 = true := by
  decide +kernel

private def seedRow172 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨172, by decide +kernel⟩

private theorem seedRow172_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow172 = true := by
  decide +kernel

private def seedRow173 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨173, by decide +kernel⟩

private theorem seedRow173_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow173 = true := by
  decide +kernel

theorem secondFarther_suffix_slice_029 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 167).take 7).all (fullHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow167_checked
  · exact seedRow168_checked
  · exact seedRow169_checked
  · exact seedRow170_checked
  · exact seedRow171_checked
  · exact seedRow172_checked
  · exact seedRow173_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
