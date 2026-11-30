import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head76 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨76, by decide +kernel⟩

private theorem head_checked76 : eighthHeadCheck 57541523968855453 25364273089539473407 head76 = true := by
  decide +kernel

private def head77 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨77, by decide +kernel⟩

private theorem head_checked77 : eighthHeadCheck 57541523968855453 25364273089539473407 head77 = true := by
  decide +kernel

private def head78 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨78, by decide +kernel⟩

private theorem head_checked78 : eighthHeadCheck 57541523968855453 25364273089539473407 head78 = true := by
  decide +kernel

private def head79 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨79, by decide +kernel⟩

private theorem head_checked79 : eighthHeadCheck 57541523968855453 25364273089539473407 head79 = true := by
  decide +kernel

private def head80 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨80, by decide +kernel⟩

private theorem head_checked80 : eighthHeadCheck 57541523968855453 25364273089539473407 head80 = true := by
  decide +kernel

private def head81 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨81, by decide +kernel⟩

private theorem head_checked81 : eighthHeadCheck 57541523968855453 25364273089539473407 head81 = true := by
  decide +kernel

private def head82 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨82, by decide +kernel⟩

private theorem head_checked82 : eighthHeadCheck 57541523968855453 25364273089539473407 head82 = true := by
  decide +kernel

private def head83 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨83, by decide +kernel⟩

private theorem head_checked83 : eighthHeadCheck 57541523968855453 25364273089539473407 head83 = true := by
  decide +kernel

private def head84 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨84, by decide +kernel⟩

private theorem head_checked84 : eighthHeadCheck 57541523968855453 25364273089539473407 head84 = true := by
  decide +kernel

private def head85 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨85, by decide +kernel⟩

private theorem head_checked85 : eighthHeadCheck 57541523968855453 25364273089539473407 head85 = true := by
  decide +kernel

theorem secondNear_suffix_slice_007 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 76).take 10).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked76
  · exact head_checked77
  · exact head_checked78
  · exact head_checked79
  · exact head_checked80
  · exact head_checked81
  · exact head_checked82
  · exact head_checked83
  · exact head_checked84
  · exact head_checked85

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
