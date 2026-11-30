import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow0 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨0, by decide +kernel⟩

private theorem seedRow0_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow0 = true := by
  decide +kernel

private def seedRow1 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨1, by decide +kernel⟩

private theorem seedRow1_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow1 = true := by
  decide +kernel

private def seedRow2 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨2, by decide +kernel⟩

private theorem seedRow2_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow2 = true := by
  decide +kernel

private def seedRow3 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨3, by decide +kernel⟩

private theorem seedRow3_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow3 = true := by
  decide +kernel

theorem secondFarther_suffix_slice_000 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 0).take 4).all (fullHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow0_checked
  · exact seedRow1_checked
  · exact seedRow2_checked
  · exact seedRow3_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
