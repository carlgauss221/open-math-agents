import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head503 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨503, by decide +kernel⟩

private theorem head_503_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head503).drop 0).take 5).all (eighthFourthCheck 57541523965341613 25364273089539473407 head503) = true := by
  decide +kernel

private theorem head_503_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head503).drop 5).take 7).all (eighthFourthCheck 57541523965341613 25364273089539473407 head503) = true := by
  decide +kernel

private theorem head_checked503 : eighthHeadCheck 57541523965341613 25364273089539473407 head503 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head503).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head503) = true
  refine all_of_verified_fourth_slice head_503_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head503).drop 5).all (eighthFourthCheck 57541523965341613 25364273089539473407 head503) = true
  refine all_of_verified_fourth_slice head_503_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head503).drop 12).all (eighthFourthCheck 57541523965341613 25364273089539473407 head503) = true
  decide +kernel

private def head504 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨504, by decide +kernel⟩

private theorem head_504_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head504).drop 0).take 4).all (eighthFourthCheck 57541523965341613 25364273089539473407 head504) = true := by
  decide +kernel

private theorem head_504_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head504).drop 4).take 7).all (eighthFourthCheck 57541523965341613 25364273089539473407 head504) = true := by
  decide +kernel

private theorem head_checked504 : eighthHeadCheck 57541523965341613 25364273089539473407 head504 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head504).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head504) = true
  refine all_of_verified_fourth_slice head_504_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head504).drop 4).all (eighthFourthCheck 57541523965341613 25364273089539473407 head504) = true
  refine all_of_verified_fourth_slice head_504_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head504).drop 11).all (eighthFourthCheck 57541523965341613 25364273089539473407 head504) = true
  decide +kernel

private def head505 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨505, by decide +kernel⟩

private theorem head_checked505 : eighthHeadCheck 57541523965341613 25364273089539473407 head505 = true := by
  decide +kernel

private def head506 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨506, by decide +kernel⟩

private theorem head_checked506 : eighthHeadCheck 57541523965341613 25364273089539473407 head506 = true := by
  decide +kernel

private def head507 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨507, by decide +kernel⟩

private theorem head_checked507 : eighthHeadCheck 57541523965341613 25364273089539473407 head507 = true := by
  decide +kernel

private def head508 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨508, by decide +kernel⟩

private theorem head_checked508 : eighthHeadCheck 57541523965341613 25364273089539473407 head508 = true := by
  decide +kernel

private def head509 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨509, by decide +kernel⟩

private theorem head_checked509 : eighthHeadCheck 57541523965341613 25364273089539473407 head509 = true := by
  decide +kernel

private def head510 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨510, by decide +kernel⟩

private theorem head_checked510 : eighthHeadCheck 57541523965341613 25364273089539473407 head510 = true := by
  decide +kernel

theorem firstNear_suffix_slice_053 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 503).take 8).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked503
  · exact head_checked504
  · exact head_checked505
  · exact head_checked506
  · exact head_checked507
  · exact head_checked508
  · exact head_checked509
  · exact head_checked510

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
