import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head126 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨126, by decide +kernel⟩

private theorem head_checked126 : eighthHeadCheck 57541523968855453 40509232342592651263 head126 = true := by
  decide +kernel

private def head127 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨127, by decide +kernel⟩

private theorem head_checked127 : eighthHeadCheck 57541523968855453 40509232342592651263 head127 = true := by
  decide +kernel

private def head128 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨128, by decide +kernel⟩

private theorem head_128_part_0 :
    (((eighthFourthChoices 57541523968855453 40509232342592651263 head128).drop 0).take 4).all (eighthFourthCheck 57541523968855453 40509232342592651263 head128) = true := by
  decide +kernel

private theorem head_128_part_1 :
    (((eighthFourthChoices 57541523968855453 40509232342592651263 head128).drop 4).take 8).all (eighthFourthCheck 57541523968855453 40509232342592651263 head128) = true := by
  decide +kernel

private theorem head_checked128 : eighthHeadCheck 57541523968855453 40509232342592651263 head128 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head128).drop 0).all (eighthFourthCheck 57541523968855453 40509232342592651263 head128) = true
  refine all_of_verified_fourth_slice head_128_part_0 ?_
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head128).drop 4).all (eighthFourthCheck 57541523968855453 40509232342592651263 head128) = true
  refine all_of_verified_fourth_slice head_128_part_1 ?_
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head128).drop 12).all (eighthFourthCheck 57541523968855453 40509232342592651263 head128) = true
  decide +kernel

private def head129 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨129, by decide +kernel⟩

private theorem head_checked129 : eighthHeadCheck 57541523968855453 40509232342592651263 head129 = true := by
  decide +kernel

private def head130 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨130, by decide +kernel⟩

private theorem head_checked130 : eighthHeadCheck 57541523968855453 40509232342592651263 head130 = true := by
  decide +kernel

private def head131 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨131, by decide +kernel⟩

private theorem head_checked131 : eighthHeadCheck 57541523968855453 40509232342592651263 head131 = true := by
  decide +kernel

theorem secondFarther_suffix_slice_010 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 126).take 6).all (eighthHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked126
  · exact head_checked127
  · exact head_checked128
  · exact head_checked129
  · exact head_checked130
  · exact head_checked131

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
