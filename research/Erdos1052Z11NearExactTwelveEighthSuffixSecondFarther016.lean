import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head191 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨191, by decide +kernel⟩

private theorem head_191_part_0 :
    (((eighthFourthChoices 57541523968855453 40509232342592651263 head191).drop 0).take 4).all (eighthFourthCheck 57541523968855453 40509232342592651263 head191) = true := by
  decide +kernel

private theorem head_191_part_1 :
    (((eighthFourthChoices 57541523968855453 40509232342592651263 head191).drop 4).take 5).all (eighthFourthCheck 57541523968855453 40509232342592651263 head191) = true := by
  decide +kernel

private theorem head_checked191 : eighthHeadCheck 57541523968855453 40509232342592651263 head191 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head191).drop 0).all (eighthFourthCheck 57541523968855453 40509232342592651263 head191) = true
  refine all_of_verified_fourth_slice head_191_part_0 ?_
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head191).drop 4).all (eighthFourthCheck 57541523968855453 40509232342592651263 head191) = true
  refine all_of_verified_fourth_slice head_191_part_1 ?_
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head191).drop 9).all (eighthFourthCheck 57541523968855453 40509232342592651263 head191) = true
  decide +kernel

private def head192 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨192, by decide +kernel⟩

private theorem head_192_part_0 :
    (((eighthFourthChoices 57541523968855453 40509232342592651263 head192).drop 0).take 2).all (eighthFourthCheck 57541523968855453 40509232342592651263 head192) = true := by
  decide +kernel

private theorem head_192_part_1 :
    (((eighthFourthChoices 57541523968855453 40509232342592651263 head192).drop 2).take 6).all (eighthFourthCheck 57541523968855453 40509232342592651263 head192) = true := by
  decide +kernel

private theorem head_checked192 : eighthHeadCheck 57541523968855453 40509232342592651263 head192 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head192).drop 0).all (eighthFourthCheck 57541523968855453 40509232342592651263 head192) = true
  refine all_of_verified_fourth_slice head_192_part_0 ?_
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head192).drop 2).all (eighthFourthCheck 57541523968855453 40509232342592651263 head192) = true
  refine all_of_verified_fourth_slice head_192_part_1 ?_
  change ((eighthFourthChoices 57541523968855453 40509232342592651263 head192).drop 8).all (eighthFourthCheck 57541523968855453 40509232342592651263 head192) = true
  decide +kernel

private def head193 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨193, by decide +kernel⟩

private theorem head_checked193 : eighthHeadCheck 57541523968855453 40509232342592651263 head193 = true := by
  decide +kernel

private def head194 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨194, by decide +kernel⟩

private theorem head_checked194 : eighthHeadCheck 57541523968855453 40509232342592651263 head194 = true := by
  decide +kernel

private def head195 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨195, by decide +kernel⟩

private theorem head_checked195 : eighthHeadCheck 57541523968855453 40509232342592651263 head195 = true := by
  decide +kernel

private def head196 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨196, by decide +kernel⟩

private theorem head_checked196 : eighthHeadCheck 57541523968855453 40509232342592651263 head196 = true := by
  decide +kernel

private def head197 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨197, by decide +kernel⟩

private theorem head_checked197 : eighthHeadCheck 57541523968855453 40509232342592651263 head197 = true := by
  decide +kernel

private def head198 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨198, by decide +kernel⟩

private theorem head_checked198 : eighthHeadCheck 57541523968855453 40509232342592651263 head198 = true := by
  decide +kernel

private def head199 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨199, by decide +kernel⟩

private theorem head_checked199 : eighthHeadCheck 57541523968855453 40509232342592651263 head199 = true := by
  decide +kernel

private def head200 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨200, by decide +kernel⟩

private theorem head_checked200 : eighthHeadCheck 57541523968855453 40509232342592651263 head200 = true := by
  decide +kernel

private def head201 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨201, by decide +kernel⟩

private theorem head_checked201 : eighthHeadCheck 57541523968855453 40509232342592651263 head201 = true := by
  decide +kernel

private def head202 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨202, by decide +kernel⟩

private theorem head_checked202 : eighthHeadCheck 57541523968855453 40509232342592651263 head202 = true := by
  decide +kernel

private def head203 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨203, by decide +kernel⟩

private theorem head_checked203 : eighthHeadCheck 57541523968855453 40509232342592651263 head203 = true := by
  decide +kernel

private def head204 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨204, by decide +kernel⟩

private theorem head_checked204 : eighthHeadCheck 57541523968855453 40509232342592651263 head204 = true := by
  decide +kernel

private def head205 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 40509232342592651263).get ⟨205, by decide +kernel⟩

private theorem head_checked205 : eighthHeadCheck 57541523968855453 40509232342592651263 head205 = true := by
  decide +kernel

theorem secondFarther_suffix_slice_016 :
    (((seedHeadRows 57541523968855453 40509232342592651263).drop 191).take 15).all (eighthHeadCheck 57541523968855453 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked191
  · exact head_checked192
  · exact head_checked193
  · exact head_checked194
  · exact head_checked195
  · exact head_checked196
  · exact head_checked197
  · exact head_checked198
  · exact head_checked199
  · exact head_checked200
  · exact head_checked201
  · exact head_checked202
  · exact head_checked203
  · exact head_checked204
  · exact head_checked205

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
