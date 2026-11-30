import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow160 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨160, by decide +kernel⟩

private theorem seedRow160_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow160 = true := by
  decide +kernel

private def seedRow161 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨161, by decide +kernel⟩

private theorem seedRow161_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow161 = true := by
  decide +kernel

private def seedRow162 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨162, by decide +kernel⟩

private theorem seedRow162_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow162 = true := by
  decide +kernel

private def seedRow163 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨163, by decide +kernel⟩

private theorem seedRow163_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow163 = true := by
  decide +kernel

private def seedRow164 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨164, by decide +kernel⟩

private theorem seedRow164_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow164 = true := by
  decide +kernel

private def seedRow165 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨165, by decide +kernel⟩

private theorem seedRow165_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow165 = true := by
  decide +kernel

private def seedRow166 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨166, by decide +kernel⟩

private theorem seedRow166_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow166 = true := by
  decide +kernel

private def seedRow167 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨167, by decide +kernel⟩

private theorem seedRow167_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow167 = true := by
  decide +kernel

private def seedRow168 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨168, by decide +kernel⟩

private theorem seedRow168_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow168 = true := by
  decide +kernel

private def seedRow169 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨169, by decide +kernel⟩

private theorem seedRow169_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow169 = true := by
  decide +kernel

private def seedRow170 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨170, by decide +kernel⟩

private theorem seedRow170_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow170 = true := by
  decide +kernel

theorem secondNear_suffix_slice_027 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 160).take 11).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow160_checked
  · exact seedRow161_checked
  · exact seedRow162_checked
  · exact seedRow163_checked
  · exact seedRow164_checked
  · exact seedRow165_checked
  · exact seedRow166_checked
  · exact seedRow167_checked
  · exact seedRow168_checked
  · exact seedRow169_checked
  · exact seedRow170_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
