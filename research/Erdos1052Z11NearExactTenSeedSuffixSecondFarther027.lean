import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow148 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨148, by decide +kernel⟩

private theorem seedRow148_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow148 = true := by
  decide +kernel

private def seedRow149 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨149, by decide +kernel⟩

private theorem seedRow149_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow149 = true := by
  decide +kernel

private def seedRow150 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨150, by decide +kernel⟩

private theorem seedRow150_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow150 = true := by
  decide +kernel

private def seedRow151 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨151, by decide +kernel⟩

private theorem seedRow151_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow151 = true := by
  decide +kernel

private def seedRow152 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨152, by decide +kernel⟩

private theorem seedRow152_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow152 = true := by
  decide +kernel

private def seedRow153 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨153, by decide +kernel⟩

private theorem seedRow153_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow153 = true := by
  decide +kernel

private def seedRow154 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨154, by decide +kernel⟩

private theorem seedRow154_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow154 = true := by
  decide +kernel

private def seedRow155 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨155, by decide +kernel⟩

private theorem seedRow155_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow155 = true := by
  decide +kernel

private def seedRow156 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨156, by decide +kernel⟩

private theorem seedRow156_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow156 = true := by
  decide +kernel

private def seedRow157 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨157, by decide +kernel⟩

private theorem seedRow157_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow157 = true := by
  decide +kernel

private def seedRow158 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨158, by decide +kernel⟩

private theorem seedRow158_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow158 = true := by
  decide +kernel

private def seedRow159 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨159, by decide +kernel⟩

private theorem seedRow159_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow159 = true := by
  decide +kernel

private def seedRow160 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨160, by decide +kernel⟩

private theorem seedRow160_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow160 = true := by
  decide +kernel

private def seedRow161 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨161, by decide +kernel⟩

private theorem seedRow161_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow161 = true := by
  decide +kernel

private def seedRow162 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨162, by decide +kernel⟩

private theorem seedRow162_checked : fullHeadCheck 57541523968855453 40509232342592651263 seedRow162 = true := by
  decide +kernel

theorem secondFarther_suffix_slice_027 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 148).take 15).all (fullHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow148_checked
  · exact seedRow149_checked
  · exact seedRow150_checked
  · exact seedRow151_checked
  · exact seedRow152_checked
  · exact seedRow153_checked
  · exact seedRow154_checked
  · exact seedRow155_checked
  · exact seedRow156_checked
  · exact seedRow157_checked
  · exact seedRow158_checked
  · exact seedRow159_checked
  · exact seedRow160_checked
  · exact seedRow161_checked
  · exact seedRow162_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
