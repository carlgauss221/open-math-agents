import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head158 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨158, by decide +kernel⟩

private theorem head_158_part_0 :
    (((eighthFourthChoices 57541523968855453 25364273089539473407 head158).drop 0).take 6).all (eighthFourthCheck 57541523968855453 25364273089539473407 head158) = true := by
  decide +kernel

private theorem head_158_part_1 :
    (((eighthFourthChoices 57541523968855453 25364273089539473407 head158).drop 6).take 7).all (eighthFourthCheck 57541523968855453 25364273089539473407 head158) = true := by
  decide +kernel

private theorem head_checked158 : eighthHeadCheck 57541523968855453 25364273089539473407 head158 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523968855453 25364273089539473407 head158).drop 0).all (eighthFourthCheck 57541523968855453 25364273089539473407 head158) = true
  refine all_of_verified_fourth_slice head_158_part_0 ?_
  change ((eighthFourthChoices 57541523968855453 25364273089539473407 head158).drop 6).all (eighthFourthCheck 57541523968855453 25364273089539473407 head158) = true
  refine all_of_verified_fourth_slice head_158_part_1 ?_
  change ((eighthFourthChoices 57541523968855453 25364273089539473407 head158).drop 13).all (eighthFourthCheck 57541523968855453 25364273089539473407 head158) = true
  decide +kernel

private def head159 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨159, by decide +kernel⟩

private theorem head_checked159 : eighthHeadCheck 57541523968855453 25364273089539473407 head159 = true := by
  decide +kernel

private def head160 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨160, by decide +kernel⟩

private theorem head_checked160 : eighthHeadCheck 57541523968855453 25364273089539473407 head160 = true := by
  decide +kernel

private def head161 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨161, by decide +kernel⟩

private theorem head_checked161 : eighthHeadCheck 57541523968855453 25364273089539473407 head161 = true := by
  decide +kernel

private def head162 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨162, by decide +kernel⟩

private theorem head_checked162 : eighthHeadCheck 57541523968855453 25364273089539473407 head162 = true := by
  decide +kernel

private def head163 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨163, by decide +kernel⟩

private theorem head_checked163 : eighthHeadCheck 57541523968855453 25364273089539473407 head163 = true := by
  decide +kernel

private def head164 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨164, by decide +kernel⟩

private theorem head_checked164 : eighthHeadCheck 57541523968855453 25364273089539473407 head164 = true := by
  decide +kernel

private def head165 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨165, by decide +kernel⟩

private theorem head_checked165 : eighthHeadCheck 57541523968855453 25364273089539473407 head165 = true := by
  decide +kernel

private def head166 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨166, by decide +kernel⟩

private theorem head_checked166 : eighthHeadCheck 57541523968855453 25364273089539473407 head166 = true := by
  decide +kernel

private def head167 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨167, by decide +kernel⟩

private theorem head_checked167 : eighthHeadCheck 57541523968855453 25364273089539473407 head167 = true := by
  decide +kernel

private def head168 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨168, by decide +kernel⟩

private theorem head_checked168 : eighthHeadCheck 57541523968855453 25364273089539473407 head168 = true := by
  decide +kernel

theorem secondNear_suffix_slice_015 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 158).take 11).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked158
  · exact head_checked159
  · exact head_checked160
  · exact head_checked161
  · exact head_checked162
  · exact head_checked163
  · exact head_checked164
  · exact head_checked165
  · exact head_checked166
  · exact head_checked167
  · exact head_checked168

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
