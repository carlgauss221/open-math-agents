import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow141 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨141, by decide +kernel⟩

private theorem seedRow141_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow141 = true := by
  decide +kernel

private def seedRow142 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨142, by decide +kernel⟩

private theorem seedRow142_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow142 = true := by
  decide +kernel

private def seedRow143 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨143, by decide +kernel⟩

private theorem seedRow143_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow143 = true := by
  decide +kernel

private def seedRow144 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨144, by decide +kernel⟩

private theorem seedRow144_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow144 = true := by
  decide +kernel

private def seedRow145 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨145, by decide +kernel⟩

private theorem seedRow145_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow145 = true := by
  decide +kernel

private def seedRow146 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨146, by decide +kernel⟩

private theorem seedRow146_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow146 = true := by
  decide +kernel

private def seedRow147 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨147, by decide +kernel⟩

private theorem seedRow147_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow147 = true := by
  decide +kernel

private def seedRow148 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨148, by decide +kernel⟩

private theorem seedRow148_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow148 = true := by
  decide +kernel

private def seedRow149 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨149, by decide +kernel⟩

private theorem seedRow149_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow149 = true := by
  decide +kernel

private def seedRow150 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨150, by decide +kernel⟩

private theorem seedRow150_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow150 = true := by
  decide +kernel

private def seedRow151 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨151, by decide +kernel⟩

private theorem seedRow151_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow151 = true := by
  decide +kernel

private def seedRow152 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨152, by decide +kernel⟩

private theorem seedRow152_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow152 = true := by
  decide +kernel

private def seedRow153 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨153, by decide +kernel⟩

private theorem seedRow153_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow153 = true := by
  decide +kernel

theorem secondNear_suffix_slice_025 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 141).take 13).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow141_checked
  · exact seedRow142_checked
  · exact seedRow143_checked
  · exact seedRow144_checked
  · exact seedRow145_checked
  · exact seedRow146_checked
  · exact seedRow147_checked
  · exact seedRow148_checked
  · exact seedRow149_checked
  · exact seedRow150_checked
  · exact seedRow151_checked
  · exact seedRow152_checked
  · exact seedRow153_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
