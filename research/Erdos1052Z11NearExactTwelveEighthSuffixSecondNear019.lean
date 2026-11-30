import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head212 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨212, by decide +kernel⟩

private theorem head_checked212 : eighthHeadCheck 57541523968855453 25364273089539473407 head212 = true := by
  decide +kernel

private def head213 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨213, by decide +kernel⟩

private theorem head_checked213 : eighthHeadCheck 57541523968855453 25364273089539473407 head213 = true := by
  decide +kernel

private def head214 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨214, by decide +kernel⟩

private theorem head_checked214 : eighthHeadCheck 57541523968855453 25364273089539473407 head214 = true := by
  decide +kernel

private def head215 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨215, by decide +kernel⟩

private theorem head_checked215 : eighthHeadCheck 57541523968855453 25364273089539473407 head215 = true := by
  decide +kernel

private def head216 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨216, by decide +kernel⟩

private theorem head_checked216 : eighthHeadCheck 57541523968855453 25364273089539473407 head216 = true := by
  decide +kernel

private def head217 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨217, by decide +kernel⟩

private theorem head_checked217 : eighthHeadCheck 57541523968855453 25364273089539473407 head217 = true := by
  decide +kernel

private def head218 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨218, by decide +kernel⟩

private theorem head_checked218 : eighthHeadCheck 57541523968855453 25364273089539473407 head218 = true := by
  decide +kernel

private def head219 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨219, by decide +kernel⟩

private theorem head_checked219 : eighthHeadCheck 57541523968855453 25364273089539473407 head219 = true := by
  decide +kernel

private def head220 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨220, by decide +kernel⟩

private theorem head_checked220 : eighthHeadCheck 57541523968855453 25364273089539473407 head220 = true := by
  decide +kernel

private def head221 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨221, by decide +kernel⟩

private theorem head_checked221 : eighthHeadCheck 57541523968855453 25364273089539473407 head221 = true := by
  decide +kernel

private def head222 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨222, by decide +kernel⟩

private theorem head_checked222 : eighthHeadCheck 57541523968855453 25364273089539473407 head222 = true := by
  decide +kernel

theorem secondNear_suffix_slice_019 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 212).take 11).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked212
  · exact head_checked213
  · exact head_checked214
  · exact head_checked215
  · exact head_checked216
  · exact head_checked217
  · exact head_checked218
  · exact head_checked219
  · exact head_checked220
  · exact head_checked221
  · exact head_checked222

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
