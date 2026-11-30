import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head0 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨0, by decide +kernel⟩

private theorem head_checked0 : eighthHeadCheck 57541523965341613 25364273089539473407 head0 = true := by
  decide +kernel

private def head1 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨1, by decide +kernel⟩

private theorem head_1_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head1).drop 0).take 4).all (eighthFourthCheck 57541523965341613 25364273089539473407 head1) = true := by
  decide +kernel

private theorem head_1_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head1).drop 4).take 10).all (eighthFourthCheck 57541523965341613 25364273089539473407 head1) = true := by
  decide +kernel

private theorem head_checked1 : eighthHeadCheck 57541523965341613 25364273089539473407 head1 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head1).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head1) = true
  refine all_of_verified_fourth_slice head_1_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head1).drop 4).all (eighthFourthCheck 57541523965341613 25364273089539473407 head1) = true
  refine all_of_verified_fourth_slice head_1_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head1).drop 14).all (eighthFourthCheck 57541523965341613 25364273089539473407 head1) = true
  decide +kernel

private def head2 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨2, by decide +kernel⟩

private theorem head_checked2 : eighthHeadCheck 57541523965341613 25364273089539473407 head2 = true := by
  decide +kernel

private def head3 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨3, by decide +kernel⟩

private theorem head_checked3 : eighthHeadCheck 57541523965341613 25364273089539473407 head3 = true := by
  decide +kernel

private def head4 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨4, by decide +kernel⟩

private theorem head_checked4 : eighthHeadCheck 57541523965341613 25364273089539473407 head4 = true := by
  decide +kernel

private def head5 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨5, by decide +kernel⟩

private theorem head_checked5 : eighthHeadCheck 57541523965341613 25364273089539473407 head5 = true := by
  decide +kernel

private def head6 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨6, by decide +kernel⟩

private theorem head_checked6 : eighthHeadCheck 57541523965341613 25364273089539473407 head6 = true := by
  decide +kernel

private def head7 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨7, by decide +kernel⟩

private theorem head_checked7 : eighthHeadCheck 57541523965341613 25364273089539473407 head7 = true := by
  decide +kernel

theorem firstNear_suffix_slice_000 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 0).take 8).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked0
  · exact head_checked1
  · exact head_checked2
  · exact head_checked3
  · exact head_checked4
  · exact head_checked5
  · exact head_checked6
  · exact head_checked7

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
