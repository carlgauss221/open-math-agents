import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow116 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨116, by decide +kernel⟩

private theorem seedRow116_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow116 = true := by
  decide +kernel

private def seedRow117 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨117, by decide +kernel⟩

private theorem seedRow117_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow117 = true := by
  decide +kernel

private def seedRow118 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨118, by decide +kernel⟩

private theorem seedRow118_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow118 = true := by
  decide +kernel

private def seedRow119 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨119, by decide +kernel⟩

private theorem seedRow119_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow119 = true := by
  decide +kernel

private def seedRow120 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨120, by decide +kernel⟩

private theorem seedRow120_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow120 = true := by
  decide +kernel

private def seedRow121 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨121, by decide +kernel⟩

private theorem seedRow121_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow121 = true := by
  decide +kernel

private def seedRow122 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨122, by decide +kernel⟩

private theorem seedRow122_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow122 = true := by
  decide +kernel

private def seedRow123 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨123, by decide +kernel⟩

private theorem seedRow123_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow123 = true := by
  decide +kernel

private def seedRow124 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨124, by decide +kernel⟩

private theorem seedRow124_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow124 = true := by
  decide +kernel

private def seedRow125 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨125, by decide +kernel⟩

private theorem seedRow125_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow125 = true := by
  decide +kernel

theorem secondFarther_suffix_slice_019 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 116).take 10).all (fullHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow116_checked
  · exact seedRow117_checked
  · exact seedRow118_checked
  · exact seedRow119_checked
  · exact seedRow120_checked
  · exact seedRow121_checked
  · exact seedRow122_checked
  · exact seedRow123_checked
  · exact seedRow124_checked
  · exact seedRow125_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
