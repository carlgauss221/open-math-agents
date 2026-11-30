import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head80 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨80, by decide +kernel⟩

private theorem head_checked80 : eighthHeadCheck 57541523965341613 25364273089539473407 head80 = true := by
  decide +kernel

private def head81 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨81, by decide +kernel⟩

private theorem head_checked81 : eighthHeadCheck 57541523965341613 25364273089539473407 head81 = true := by
  decide +kernel

private def head82 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨82, by decide +kernel⟩

private theorem head_checked82 : eighthHeadCheck 57541523965341613 25364273089539473407 head82 = true := by
  decide +kernel

private def head83 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨83, by decide +kernel⟩

private theorem head_checked83 : eighthHeadCheck 57541523965341613 25364273089539473407 head83 = true := by
  decide +kernel

private def head84 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨84, by decide +kernel⟩

private theorem head_checked84 : eighthHeadCheck 57541523965341613 25364273089539473407 head84 = true := by
  decide +kernel

private def head85 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨85, by decide +kernel⟩

private theorem head_checked85 : eighthHeadCheck 57541523965341613 25364273089539473407 head85 = true := by
  decide +kernel

private def head86 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨86, by decide +kernel⟩

private theorem head_checked86 : eighthHeadCheck 57541523965341613 25364273089539473407 head86 = true := by
  decide +kernel

private def head87 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨87, by decide +kernel⟩

private theorem head_87_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head87).drop 0).take 4).all (eighthFourthCheck 57541523965341613 25364273089539473407 head87) = true := by
  decide +kernel

private theorem head_87_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head87).drop 4).take 9).all (eighthFourthCheck 57541523965341613 25364273089539473407 head87) = true := by
  decide +kernel

private theorem head_checked87 : eighthHeadCheck 57541523965341613 25364273089539473407 head87 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head87).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head87) = true
  refine all_of_verified_fourth_slice head_87_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head87).drop 4).all (eighthFourthCheck 57541523965341613 25364273089539473407 head87) = true
  refine all_of_verified_fourth_slice head_87_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head87).drop 13).all (eighthFourthCheck 57541523965341613 25364273089539473407 head87) = true
  decide +kernel

private def head88 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨88, by decide +kernel⟩

private theorem head_88_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head88).drop 0).take 5).all (eighthFourthCheck 57541523965341613 25364273089539473407 head88) = true := by
  decide +kernel

private theorem head_88_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head88).drop 5).take 9).all (eighthFourthCheck 57541523965341613 25364273089539473407 head88) = true := by
  decide +kernel

private theorem head_checked88 : eighthHeadCheck 57541523965341613 25364273089539473407 head88 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head88).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head88) = true
  refine all_of_verified_fourth_slice head_88_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head88).drop 5).all (eighthFourthCheck 57541523965341613 25364273089539473407 head88) = true
  refine all_of_verified_fourth_slice head_88_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head88).drop 14).all (eighthFourthCheck 57541523965341613 25364273089539473407 head88) = true
  decide +kernel

theorem firstNear_suffix_slice_009 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 80).take 9).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked80
  · exact head_checked81
  · exact head_checked82
  · exact head_checked83
  · exact head_checked84
  · exact head_checked85
  · exact head_checked86
  · exact head_checked87
  · exact head_checked88

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
