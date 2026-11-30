import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head280 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨280, by decide +kernel⟩

private theorem head_280_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head280).drop 0).take 8).all (eighthFourthCheck 57541523965341613 25364273089539473407 head280) = true := by
  decide +kernel

private theorem head_280_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head280).drop 8).take 6).all (eighthFourthCheck 57541523965341613 25364273089539473407 head280) = true := by
  decide +kernel

private theorem head_checked280 : eighthHeadCheck 57541523965341613 25364273089539473407 head280 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head280).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head280) = true
  refine all_of_verified_fourth_slice head_280_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head280).drop 8).all (eighthFourthCheck 57541523965341613 25364273089539473407 head280) = true
  refine all_of_verified_fourth_slice head_280_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head280).drop 14).all (eighthFourthCheck 57541523965341613 25364273089539473407 head280) = true
  decide +kernel

private def head281 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨281, by decide +kernel⟩

private theorem head_281_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head281).drop 0).take 3).all (eighthFourthCheck 57541523965341613 25364273089539473407 head281) = true := by
  decide +kernel

private theorem head_281_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head281).drop 3).take 4).all (eighthFourthCheck 57541523965341613 25364273089539473407 head281) = true := by
  decide +kernel

private theorem head_281_part_2 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head281).drop 7).take 7).all (eighthFourthCheck 57541523965341613 25364273089539473407 head281) = true := by
  decide +kernel

private theorem head_checked281 : eighthHeadCheck 57541523965341613 25364273089539473407 head281 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head281).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head281) = true
  refine all_of_verified_fourth_slice head_281_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head281).drop 3).all (eighthFourthCheck 57541523965341613 25364273089539473407 head281) = true
  refine all_of_verified_fourth_slice head_281_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head281).drop 7).all (eighthFourthCheck 57541523965341613 25364273089539473407 head281) = true
  refine all_of_verified_fourth_slice head_281_part_2 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head281).drop 14).all (eighthFourthCheck 57541523965341613 25364273089539473407 head281) = true
  decide +kernel

private def head282 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨282, by decide +kernel⟩

private theorem head_checked282 : eighthHeadCheck 57541523965341613 25364273089539473407 head282 = true := by
  decide +kernel

private def head283 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨283, by decide +kernel⟩

private theorem head_283_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head283).drop 0).take 4).all (eighthFourthCheck 57541523965341613 25364273089539473407 head283) = true := by
  decide +kernel

private theorem head_283_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head283).drop 4).take 8).all (eighthFourthCheck 57541523965341613 25364273089539473407 head283) = true := by
  decide +kernel

private theorem head_checked283 : eighthHeadCheck 57541523965341613 25364273089539473407 head283 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head283).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head283) = true
  refine all_of_verified_fourth_slice head_283_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head283).drop 4).all (eighthFourthCheck 57541523965341613 25364273089539473407 head283) = true
  refine all_of_verified_fourth_slice head_283_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head283).drop 12).all (eighthFourthCheck 57541523965341613 25364273089539473407 head283) = true
  decide +kernel

theorem firstNear_suffix_slice_030 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 280).take 4).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked280
  · exact head_checked281
  · exact head_checked282
  · exact head_checked283

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
