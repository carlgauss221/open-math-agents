import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head149 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨149, by decide +kernel⟩

private theorem head_149_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head149).drop 0).take 3).all (eighthFourthCheck 57541523965341613 25364273089539473407 head149) = true := by
  decide +kernel

private theorem head_149_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head149).drop 3).take 5).all (eighthFourthCheck 57541523965341613 25364273089539473407 head149) = true := by
  decide +kernel

private theorem head_149_part_2 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head149).drop 8).take 6).all (eighthFourthCheck 57541523965341613 25364273089539473407 head149) = true := by
  decide +kernel

private theorem head_checked149 : eighthHeadCheck 57541523965341613 25364273089539473407 head149 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head149).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head149) = true
  refine all_of_verified_fourth_slice head_149_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head149).drop 3).all (eighthFourthCheck 57541523965341613 25364273089539473407 head149) = true
  refine all_of_verified_fourth_slice head_149_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head149).drop 8).all (eighthFourthCheck 57541523965341613 25364273089539473407 head149) = true
  refine all_of_verified_fourth_slice head_149_part_2 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head149).drop 14).all (eighthFourthCheck 57541523965341613 25364273089539473407 head149) = true
  decide +kernel

private def head150 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨150, by decide +kernel⟩

private theorem head_150_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head150).drop 0).take 3).all (eighthFourthCheck 57541523965341613 25364273089539473407 head150) = true := by
  decide +kernel

private theorem head_150_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head150).drop 3).take 5).all (eighthFourthCheck 57541523965341613 25364273089539473407 head150) = true := by
  decide +kernel

private theorem head_150_part_2 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head150).drop 8).take 5).all (eighthFourthCheck 57541523965341613 25364273089539473407 head150) = true := by
  decide +kernel

private theorem head_checked150 : eighthHeadCheck 57541523965341613 25364273089539473407 head150 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head150).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head150) = true
  refine all_of_verified_fourth_slice head_150_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head150).drop 3).all (eighthFourthCheck 57541523965341613 25364273089539473407 head150) = true
  refine all_of_verified_fourth_slice head_150_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head150).drop 8).all (eighthFourthCheck 57541523965341613 25364273089539473407 head150) = true
  refine all_of_verified_fourth_slice head_150_part_2 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head150).drop 13).all (eighthFourthCheck 57541523965341613 25364273089539473407 head150) = true
  decide +kernel

private def head151 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨151, by decide +kernel⟩

private theorem head_151_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head151).drop 0).take 5).all (eighthFourthCheck 57541523965341613 25364273089539473407 head151) = true := by
  decide +kernel

private theorem head_151_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head151).drop 5).take 8).all (eighthFourthCheck 57541523965341613 25364273089539473407 head151) = true := by
  decide +kernel

private theorem head_151_part_2 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head151).drop 13).take 1).all (eighthFourthCheck 57541523965341613 25364273089539473407 head151) = true := by
  decide +kernel

private theorem head_checked151 : eighthHeadCheck 57541523965341613 25364273089539473407 head151 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head151).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head151) = true
  refine all_of_verified_fourth_slice head_151_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head151).drop 5).all (eighthFourthCheck 57541523965341613 25364273089539473407 head151) = true
  refine all_of_verified_fourth_slice head_151_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head151).drop 13).all (eighthFourthCheck 57541523965341613 25364273089539473407 head151) = true
  refine all_of_verified_fourth_slice head_151_part_2 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head151).drop 14).all (eighthFourthCheck 57541523965341613 25364273089539473407 head151) = true
  decide +kernel

theorem firstNear_suffix_slice_016 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 149).take 3).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked149
  · exact head_checked150
  · exact head_checked151

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
