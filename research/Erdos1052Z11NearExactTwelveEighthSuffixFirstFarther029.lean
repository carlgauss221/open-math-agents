import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head270 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨270, by decide +kernel⟩

private theorem head_checked270 : eighthHeadCheck 57541523965341613 40509232342592651263 head270 = true := by
  decide +kernel

private def head271 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨271, by decide +kernel⟩

private theorem head_checked271 : eighthHeadCheck 57541523965341613 40509232342592651263 head271 = true := by
  decide +kernel

private def head272 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨272, by decide +kernel⟩

private theorem head_checked272 : eighthHeadCheck 57541523965341613 40509232342592651263 head272 = true := by
  decide +kernel

private def head273 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨273, by decide +kernel⟩

private theorem head_checked273 : eighthHeadCheck 57541523965341613 40509232342592651263 head273 = true := by
  decide +kernel

private def head274 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨274, by decide +kernel⟩

private theorem head_checked274 : eighthHeadCheck 57541523965341613 40509232342592651263 head274 = true := by
  decide +kernel

private def head275 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨275, by decide +kernel⟩

private theorem head_checked275 : eighthHeadCheck 57541523965341613 40509232342592651263 head275 = true := by
  decide +kernel

private def head276 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨276, by decide +kernel⟩

private theorem head_checked276 : eighthHeadCheck 57541523965341613 40509232342592651263 head276 = true := by
  decide +kernel

private def head277 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨277, by decide +kernel⟩

private theorem head_checked277 : eighthHeadCheck 57541523965341613 40509232342592651263 head277 = true := by
  decide +kernel

private def head278 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨278, by decide +kernel⟩

private theorem head_checked278 : eighthHeadCheck 57541523965341613 40509232342592651263 head278 = true := by
  decide +kernel

private def head279 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨279, by decide +kernel⟩

private theorem head_checked279 : eighthHeadCheck 57541523965341613 40509232342592651263 head279 = true := by
  decide +kernel

private def head280 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨280, by decide +kernel⟩

private theorem head_280_part_0 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head280).drop 0).take 3).all (eighthFourthCheck 57541523965341613 40509232342592651263 head280) = true := by
  decide +kernel

private theorem head_280_part_1 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head280).drop 3).take 6).all (eighthFourthCheck 57541523965341613 40509232342592651263 head280) = true := by
  decide +kernel

private theorem head_280_part_2 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head280).drop 9).take 1).all (eighthFourthCheck 57541523965341613 40509232342592651263 head280) = true := by
  decide +kernel

private theorem head_checked280 : eighthHeadCheck 57541523965341613 40509232342592651263 head280 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head280).drop 0).all (eighthFourthCheck 57541523965341613 40509232342592651263 head280) = true
  refine all_of_verified_fourth_slice head_280_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head280).drop 3).all (eighthFourthCheck 57541523965341613 40509232342592651263 head280) = true
  refine all_of_verified_fourth_slice head_280_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head280).drop 9).all (eighthFourthCheck 57541523965341613 40509232342592651263 head280) = true
  refine all_of_verified_fourth_slice head_280_part_2 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head280).drop 10).all (eighthFourthCheck 57541523965341613 40509232342592651263 head280) = true
  decide +kernel

private def head281 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨281, by decide +kernel⟩

private theorem head_281_part_0 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head281).drop 0).take 2).all (eighthFourthCheck 57541523965341613 40509232342592651263 head281) = true := by
  decide +kernel

private theorem head_281_part_1 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head281).drop 2).take 5).all (eighthFourthCheck 57541523965341613 40509232342592651263 head281) = true := by
  decide +kernel

private theorem head_281_part_2 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head281).drop 7).take 2).all (eighthFourthCheck 57541523965341613 40509232342592651263 head281) = true := by
  decide +kernel

private theorem head_checked281 : eighthHeadCheck 57541523965341613 40509232342592651263 head281 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head281).drop 0).all (eighthFourthCheck 57541523965341613 40509232342592651263 head281) = true
  refine all_of_verified_fourth_slice head_281_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head281).drop 2).all (eighthFourthCheck 57541523965341613 40509232342592651263 head281) = true
  refine all_of_verified_fourth_slice head_281_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head281).drop 7).all (eighthFourthCheck 57541523965341613 40509232342592651263 head281) = true
  refine all_of_verified_fourth_slice head_281_part_2 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head281).drop 9).all (eighthFourthCheck 57541523965341613 40509232342592651263 head281) = true
  decide +kernel

theorem firstFarther_suffix_slice_029 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 270).take 12).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked270
  · exact head_checked271
  · exact head_checked272
  · exact head_checked273
  · exact head_checked274
  · exact head_checked275
  · exact head_checked276
  · exact head_checked277
  · exact head_checked278
  · exact head_checked279
  · exact head_checked280
  · exact head_checked281

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
