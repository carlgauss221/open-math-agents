import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head294 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨294, by decide +kernel⟩

private theorem head_294_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head294).drop 0).take 3).all (eighthFourthCheck 57541523965341613 25364273089539473407 head294) = true := by
  decide +kernel

private theorem head_294_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head294).drop 3).take 6).all (eighthFourthCheck 57541523965341613 25364273089539473407 head294) = true := by
  decide +kernel

private theorem head_294_part_2 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head294).drop 9).take 4).all (eighthFourthCheck 57541523965341613 25364273089539473407 head294) = true := by
  decide +kernel

private theorem head_294_part_3 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head294).drop 13).take 1).all (eighthFourthCheck 57541523965341613 25364273089539473407 head294) = true := by
  decide +kernel

private theorem head_checked294 : eighthHeadCheck 57541523965341613 25364273089539473407 head294 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head294).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head294) = true
  refine all_of_verified_fourth_slice head_294_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head294).drop 3).all (eighthFourthCheck 57541523965341613 25364273089539473407 head294) = true
  refine all_of_verified_fourth_slice head_294_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head294).drop 9).all (eighthFourthCheck 57541523965341613 25364273089539473407 head294) = true
  refine all_of_verified_fourth_slice head_294_part_2 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head294).drop 13).all (eighthFourthCheck 57541523965341613 25364273089539473407 head294) = true
  refine all_of_verified_fourth_slice head_294_part_3 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head294).drop 14).all (eighthFourthCheck 57541523965341613 25364273089539473407 head294) = true
  decide +kernel

private def head295 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨295, by decide +kernel⟩

private theorem head_checked295 : eighthHeadCheck 57541523965341613 25364273089539473407 head295 = true := by
  decide +kernel

private def head296 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨296, by decide +kernel⟩

private theorem head_checked296 : eighthHeadCheck 57541523965341613 25364273089539473407 head296 = true := by
  decide +kernel

private def head297 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨297, by decide +kernel⟩

private theorem head_297_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head297).drop 0).take 6).all (eighthFourthCheck 57541523965341613 25364273089539473407 head297) = true := by
  decide +kernel

private theorem head_297_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head297).drop 6).take 8).all (eighthFourthCheck 57541523965341613 25364273089539473407 head297) = true := by
  decide +kernel

private theorem head_checked297 : eighthHeadCheck 57541523965341613 25364273089539473407 head297 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head297).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head297) = true
  refine all_of_verified_fourth_slice head_297_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head297).drop 6).all (eighthFourthCheck 57541523965341613 25364273089539473407 head297) = true
  refine all_of_verified_fourth_slice head_297_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head297).drop 14).all (eighthFourthCheck 57541523965341613 25364273089539473407 head297) = true
  decide +kernel

theorem firstNear_suffix_slice_032 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 294).take 4).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked294
  · exact head_checked295
  · exact head_checked296
  · exact head_checked297

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
