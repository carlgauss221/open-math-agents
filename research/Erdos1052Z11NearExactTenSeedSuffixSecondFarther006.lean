import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow29 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨29, by decide +kernel⟩

private theorem seedRow29_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow29 = true := by
  decide +kernel

private def seedRow30 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨30, by decide +kernel⟩

private theorem seedRow30_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow30 = true := by
  decide +kernel

private def seedRow31 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨31, by decide +kernel⟩

private theorem seedRow31_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow31 = true := by
  decide +kernel

private def seedRow32 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨32, by decide +kernel⟩

private theorem seedRow32_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow32 = true := by
  decide +kernel

private def seedRow33 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨33, by decide +kernel⟩

private theorem seedRow33_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow33 = true := by
  decide +kernel

private def seedRow34 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨34, by decide +kernel⟩

private theorem seedRow34_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow34 = true := by
  decide +kernel

private def seedRow35 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨35, by decide +kernel⟩

private theorem seedRow35_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow35 = true := by
  decide +kernel

private def seedRow36 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨36, by decide +kernel⟩

private theorem seedRow36_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow36 = true := by
  decide +kernel

private def seedRow37 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨37, by decide +kernel⟩

private theorem seedRow37_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow37 = true := by
  decide +kernel

private def seedRow38 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨38, by decide +kernel⟩

private theorem seedRow38_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow38 = true := by
  decide +kernel

private def seedRow39 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨39, by decide +kernel⟩

private theorem seedRow39_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow39 = true := by
  decide +kernel

theorem secondFarther_suffix_slice_006 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 29).take 11).all (fullHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow29_checked
  · exact seedRow30_checked
  · exact seedRow31_checked
  · exact seedRow32_checked
  · exact seedRow33_checked
  · exact seedRow34_checked
  · exact seedRow35_checked
  · exact seedRow36_checked
  · exact seedRow37_checked
  · exact seedRow38_checked
  · exact seedRow39_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
