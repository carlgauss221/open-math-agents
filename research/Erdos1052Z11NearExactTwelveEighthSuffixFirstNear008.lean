import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head73 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨73, by decide +kernel⟩

private theorem head_checked73 : eighthHeadCheck 57541523965341613 25364273089539473407 head73 = true := by
  decide +kernel

private def head74 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨74, by decide +kernel⟩

private theorem head_checked74 : eighthHeadCheck 57541523965341613 25364273089539473407 head74 = true := by
  decide +kernel

private def head75 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨75, by decide +kernel⟩

private theorem head_checked75 : eighthHeadCheck 57541523965341613 25364273089539473407 head75 = true := by
  decide +kernel

private def head76 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨76, by decide +kernel⟩

private theorem head_checked76 : eighthHeadCheck 57541523965341613 25364273089539473407 head76 = true := by
  decide +kernel

private def head77 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨77, by decide +kernel⟩

private theorem head_77_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head77).drop 0).take 4).all (eighthFourthCheck 57541523965341613 25364273089539473407 head77) = true := by
  decide +kernel

private theorem head_77_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head77).drop 4).take 7).all (eighthFourthCheck 57541523965341613 25364273089539473407 head77) = true := by
  decide +kernel

private theorem head_checked77 : eighthHeadCheck 57541523965341613 25364273089539473407 head77 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head77).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head77) = true
  refine all_of_verified_fourth_slice head_77_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head77).drop 4).all (eighthFourthCheck 57541523965341613 25364273089539473407 head77) = true
  refine all_of_verified_fourth_slice head_77_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head77).drop 11).all (eighthFourthCheck 57541523965341613 25364273089539473407 head77) = true
  decide +kernel

private def head78 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨78, by decide +kernel⟩

private theorem head_78_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head78).drop 0).take 3).all (eighthFourthCheck 57541523965341613 25364273089539473407 head78) = true := by
  decide +kernel

private theorem head_78_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head78).drop 3).take 6).all (eighthFourthCheck 57541523965341613 25364273089539473407 head78) = true := by
  decide +kernel

private theorem head_78_part_2 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head78).drop 9).take 5).all (eighthFourthCheck 57541523965341613 25364273089539473407 head78) = true := by
  decide +kernel

private theorem head_checked78 : eighthHeadCheck 57541523965341613 25364273089539473407 head78 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head78).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head78) = true
  refine all_of_verified_fourth_slice head_78_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head78).drop 3).all (eighthFourthCheck 57541523965341613 25364273089539473407 head78) = true
  refine all_of_verified_fourth_slice head_78_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head78).drop 9).all (eighthFourthCheck 57541523965341613 25364273089539473407 head78) = true
  refine all_of_verified_fourth_slice head_78_part_2 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head78).drop 14).all (eighthFourthCheck 57541523965341613 25364273089539473407 head78) = true
  decide +kernel

private def head79 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨79, by decide +kernel⟩

private theorem head_79_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head79).drop 0).take 4).all (eighthFourthCheck 57541523965341613 25364273089539473407 head79) = true := by
  decide +kernel

private theorem head_79_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head79).drop 4).take 7).all (eighthFourthCheck 57541523965341613 25364273089539473407 head79) = true := by
  decide +kernel

private theorem head_79_part_2 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head79).drop 11).take 3).all (eighthFourthCheck 57541523965341613 25364273089539473407 head79) = true := by
  decide +kernel

private theorem head_checked79 : eighthHeadCheck 57541523965341613 25364273089539473407 head79 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head79).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head79) = true
  refine all_of_verified_fourth_slice head_79_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head79).drop 4).all (eighthFourthCheck 57541523965341613 25364273089539473407 head79) = true
  refine all_of_verified_fourth_slice head_79_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head79).drop 11).all (eighthFourthCheck 57541523965341613 25364273089539473407 head79) = true
  refine all_of_verified_fourth_slice head_79_part_2 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head79).drop 14).all (eighthFourthCheck 57541523965341613 25364273089539473407 head79) = true
  decide +kernel

theorem firstNear_suffix_slice_008 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 73).take 7).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked73
  · exact head_checked74
  · exact head_checked75
  · exact head_checked76
  · exact head_checked77
  · exact head_checked78
  · exact head_checked79

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
