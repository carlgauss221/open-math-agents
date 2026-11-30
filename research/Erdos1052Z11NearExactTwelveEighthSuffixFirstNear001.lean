import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head8 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨8, by decide +kernel⟩

private theorem head_8_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head8).drop 0).take 5).all (eighthFourthCheck 57541523965341613 25364273089539473407 head8) = true := by
  decide +kernel

private theorem head_8_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head8).drop 5).take 3).all (eighthFourthCheck 57541523965341613 25364273089539473407 head8) = true := by
  decide +kernel

private theorem head_8_part_2 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head8).drop 8).take 3).all (eighthFourthCheck 57541523965341613 25364273089539473407 head8) = true := by
  decide +kernel

private theorem head_8_part_3 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head8).drop 11).take 8).all (eighthFourthCheck 57541523965341613 25364273089539473407 head8) = true := by
  decide +kernel

private theorem head_8_part_4 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head8).drop 19).take 2).all (eighthFourthCheck 57541523965341613 25364273089539473407 head8) = true := by
  decide +kernel

private theorem head_checked8 : eighthHeadCheck 57541523965341613 25364273089539473407 head8 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head8).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head8) = true
  refine all_of_verified_fourth_slice head_8_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head8).drop 5).all (eighthFourthCheck 57541523965341613 25364273089539473407 head8) = true
  refine all_of_verified_fourth_slice head_8_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head8).drop 8).all (eighthFourthCheck 57541523965341613 25364273089539473407 head8) = true
  refine all_of_verified_fourth_slice head_8_part_2 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head8).drop 11).all (eighthFourthCheck 57541523965341613 25364273089539473407 head8) = true
  refine all_of_verified_fourth_slice head_8_part_3 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head8).drop 19).all (eighthFourthCheck 57541523965341613 25364273089539473407 head8) = true
  refine all_of_verified_fourth_slice head_8_part_4 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head8).drop 21).all (eighthFourthCheck 57541523965341613 25364273089539473407 head8) = true
  decide +kernel

private def head9 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨9, by decide +kernel⟩

private theorem head_9_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head9).drop 0).take 4).all (eighthFourthCheck 57541523965341613 25364273089539473407 head9) = true := by
  decide +kernel

private theorem head_9_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head9).drop 4).take 7).all (eighthFourthCheck 57541523965341613 25364273089539473407 head9) = true := by
  decide +kernel

private theorem head_checked9 : eighthHeadCheck 57541523965341613 25364273089539473407 head9 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head9).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head9) = true
  refine all_of_verified_fourth_slice head_9_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head9).drop 4).all (eighthFourthCheck 57541523965341613 25364273089539473407 head9) = true
  refine all_of_verified_fourth_slice head_9_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head9).drop 11).all (eighthFourthCheck 57541523965341613 25364273089539473407 head9) = true
  decide +kernel

private def head10 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨10, by decide +kernel⟩

private theorem head_checked10 : eighthHeadCheck 57541523965341613 25364273089539473407 head10 = true := by
  decide +kernel

theorem firstNear_suffix_slice_001 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 8).take 3).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked8
  · exact head_checked9
  · exact head_checked10

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
