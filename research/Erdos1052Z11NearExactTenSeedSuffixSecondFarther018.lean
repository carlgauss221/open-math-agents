import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow101 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨101, by decide +kernel⟩

private theorem seedRow101_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow101 = true := by
  decide +kernel

private def seedRow102 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨102, by decide +kernel⟩

private theorem seedRow102_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow102 = true := by
  decide +kernel

private def seedRow103 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨103, by decide +kernel⟩

private theorem seedRow103_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow103 = true := by
  decide +kernel

private def seedRow104 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨104, by decide +kernel⟩

private theorem seedRow104_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow104 = true := by
  decide +kernel

private def seedRow105 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨105, by decide +kernel⟩

private theorem seedRow105_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow105 = true := by
  decide +kernel

private def seedRow106 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨106, by decide +kernel⟩

private theorem seedRow106_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow106 = true := by
  decide +kernel

private def seedRow107 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨107, by decide +kernel⟩

private theorem seedRow107_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow107 = true := by
  decide +kernel

private def seedRow108 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨108, by decide +kernel⟩

private theorem seedRow108_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow108 = true := by
  decide +kernel

private def seedRow109 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨109, by decide +kernel⟩

private theorem seedRow109_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow109 = true := by
  decide +kernel

private def seedRow110 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨110, by decide +kernel⟩

private theorem seedRow110_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow110 = true := by
  decide +kernel

private def seedRow111 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨111, by decide +kernel⟩

private theorem seedRow111_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow111 = true := by
  decide +kernel

private def seedRow112 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨112, by decide +kernel⟩

private theorem seedRow112_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow112 = true := by
  decide +kernel

private def seedRow113 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨113, by decide +kernel⟩

private theorem seedRow113_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow113 = true := by
  decide +kernel

private def seedRow114 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨114, by decide +kernel⟩

private theorem seedRow114_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow114 = true := by
  decide +kernel

private def seedRow115 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨115, by decide +kernel⟩

private theorem seedRow115_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow115 = true := by
  decide +kernel

theorem secondFarther_suffix_slice_018 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 101).take 15).all (fullHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow101_checked
  · exact seedRow102_checked
  · exact seedRow103_checked
  · exact seedRow104_checked
  · exact seedRow105_checked
  · exact seedRow106_checked
  · exact seedRow107_checked
  · exact seedRow108_checked
  · exact seedRow109_checked
  · exact seedRow110_checked
  · exact seedRow111_checked
  · exact seedRow112_checked
  · exact seedRow113_checked
  · exact seedRow114_checked
  · exact seedRow115_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
