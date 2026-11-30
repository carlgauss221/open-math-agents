import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head465 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨465, by decide +kernel⟩

private theorem head_checked465 : eighthHeadCheck 57541523965341613 25364273089539473407 head465 = true := by
  decide +kernel

private def head466 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨466, by decide +kernel⟩

private theorem head_466_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head466).drop 0).take 3).all (eighthFourthCheck 57541523965341613 25364273089539473407 head466) = true := by
  decide +kernel

private theorem head_466_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head466).drop 3).take 7).all (eighthFourthCheck 57541523965341613 25364273089539473407 head466) = true := by
  decide +kernel

private theorem head_checked466 : eighthHeadCheck 57541523965341613 25364273089539473407 head466 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head466).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head466) = true
  refine all_of_verified_fourth_slice head_466_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head466).drop 3).all (eighthFourthCheck 57541523965341613 25364273089539473407 head466) = true
  refine all_of_verified_fourth_slice head_466_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head466).drop 10).all (eighthFourthCheck 57541523965341613 25364273089539473407 head466) = true
  decide +kernel

private def head467 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨467, by decide +kernel⟩

private theorem head_checked467 : eighthHeadCheck 57541523965341613 25364273089539473407 head467 = true := by
  decide +kernel

private def head468 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨468, by decide +kernel⟩

private theorem head_checked468 : eighthHeadCheck 57541523965341613 25364273089539473407 head468 = true := by
  decide +kernel

private def head469 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨469, by decide +kernel⟩

private theorem head_checked469 : eighthHeadCheck 57541523965341613 25364273089539473407 head469 = true := by
  decide +kernel

private def head470 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨470, by decide +kernel⟩

private theorem head_checked470 : eighthHeadCheck 57541523965341613 25364273089539473407 head470 = true := by
  decide +kernel

private def head471 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨471, by decide +kernel⟩

private theorem head_checked471 : eighthHeadCheck 57541523965341613 25364273089539473407 head471 = true := by
  decide +kernel

private def head472 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨472, by decide +kernel⟩

private theorem head_checked472 : eighthHeadCheck 57541523965341613 25364273089539473407 head472 = true := by
  decide +kernel

private def head473 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨473, by decide +kernel⟩

private theorem head_checked473 : eighthHeadCheck 57541523965341613 25364273089539473407 head473 = true := by
  decide +kernel

theorem firstNear_suffix_slice_050 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 465).take 9).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked465
  · exact head_checked466
  · exact head_checked467
  · exact head_checked468
  · exact head_checked469
  · exact head_checked470
  · exact head_checked471
  · exact head_checked472
  · exact head_checked473

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
