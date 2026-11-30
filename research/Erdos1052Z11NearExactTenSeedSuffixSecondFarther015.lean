import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow83 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨83, by decide +kernel⟩

private theorem seedRow83_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow83 = true := by
  decide +kernel

private def seedRow84 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨84, by decide +kernel⟩

private theorem seedRow84_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow84 = true := by
  decide +kernel

private def seedRow85 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨85, by decide +kernel⟩

private theorem seedRow85_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow85 = true := by
  decide +kernel

private def seedRow86 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨86, by decide +kernel⟩

private theorem seedRow86_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow86 = true := by
  decide +kernel

private def seedRow87 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨87, by decide +kernel⟩

private theorem seedRow87_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow87 = true := by
  decide +kernel

private def seedRow88 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨88, by decide +kernel⟩

private theorem seedRow88_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow88 = true := by
  decide +kernel

private def seedRow89 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨89, by decide +kernel⟩

private theorem seedRow89_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow89 = true := by
  decide +kernel

theorem secondFarther_suffix_slice_015 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 83).take 7).all (fullHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow83_checked
  · exact seedRow84_checked
  · exact seedRow85_checked
  · exact seedRow86_checked
  · exact seedRow87_checked
  · exact seedRow88_checked
  · exact seedRow89_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
