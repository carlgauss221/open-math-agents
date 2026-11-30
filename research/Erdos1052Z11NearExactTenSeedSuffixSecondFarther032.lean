import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow197 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨197, by decide +kernel⟩

private theorem seedRow197_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow197 = true := by
  decide +kernel

private def seedRow198 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨198, by decide +kernel⟩

private theorem seedRow198_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow198 = true := by
  decide +kernel

private def seedRow199 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨199, by decide +kernel⟩

private theorem seedRow199_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow199 = true := by
  decide +kernel

private def seedRow200 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨200, by decide +kernel⟩

private theorem seedRow200_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow200 = true := by
  decide +kernel

private def seedRow201 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨201, by decide +kernel⟩

private theorem seedRow201_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow201 = true := by
  decide +kernel

private def seedRow202 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨202, by decide +kernel⟩

private theorem seedRow202_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow202 = true := by
  decide +kernel

private def seedRow203 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨203, by decide +kernel⟩

private theorem seedRow203_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow203 = true := by
  decide +kernel

private def seedRow204 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨204, by decide +kernel⟩

private theorem seedRow204_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow204 = true := by
  decide +kernel

private def seedRow205 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨205, by decide +kernel⟩

private theorem seedRow205_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow205 = true := by
  decide +kernel

private def seedRow206 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨206, by decide +kernel⟩

private theorem seedRow206_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow206 = true := by
  decide +kernel

private def seedRow207 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨207, by decide +kernel⟩

private theorem seedRow207_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow207 = true := by
  decide +kernel

private def seedRow208 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨208, by decide +kernel⟩

private theorem seedRow208_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow208 = true := by
  decide +kernel

private def seedRow209 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨209, by decide +kernel⟩

private theorem seedRow209_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow209 = true := by
  decide +kernel

private def seedRow210 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨210, by decide +kernel⟩

private theorem seedRow210_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow210 = true := by
  decide +kernel

private def seedRow211 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨211, by decide +kernel⟩

private theorem seedRow211_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow211 = true := by
  decide +kernel

private def seedRow212 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨212, by decide +kernel⟩

private theorem seedRow212_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow212 = true := by
  decide +kernel

theorem secondFarther_suffix_slice_032 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 197).take 16).all (fullHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow197_checked
  · exact seedRow198_checked
  · exact seedRow199_checked
  · exact seedRow200_checked
  · exact seedRow201_checked
  · exact seedRow202_checked
  · exact seedRow203_checked
  · exact seedRow204_checked
  · exact seedRow205_checked
  · exact seedRow206_checked
  · exact seedRow207_checked
  · exact seedRow208_checked
  · exact seedRow209_checked
  · exact seedRow210_checked
  · exact seedRow211_checked
  · exact seedRow212_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
