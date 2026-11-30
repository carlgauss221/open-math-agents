import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head86 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨86, by decide +kernel⟩

private theorem head_checked86 : eighthHeadCheck 57541523968855453 25364273089539473407 head86 = true := by
  decide +kernel

private def head87 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨87, by decide +kernel⟩

private theorem head_checked87 : eighthHeadCheck 57541523968855453 25364273089539473407 head87 = true := by
  decide +kernel

private def head88 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨88, by decide +kernel⟩

private theorem head_checked88 : eighthHeadCheck 57541523968855453 25364273089539473407 head88 = true := by
  decide +kernel

private def head89 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨89, by decide +kernel⟩

private theorem head_checked89 : eighthHeadCheck 57541523968855453 25364273089539473407 head89 = true := by
  decide +kernel

private def head90 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨90, by decide +kernel⟩

private theorem head_checked90 : eighthHeadCheck 57541523968855453 25364273089539473407 head90 = true := by
  decide +kernel

private def head91 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨91, by decide +kernel⟩

private theorem head_checked91 : eighthHeadCheck 57541523968855453 25364273089539473407 head91 = true := by
  decide +kernel

private def head92 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨92, by decide +kernel⟩

private theorem head_checked92 : eighthHeadCheck 57541523968855453 25364273089539473407 head92 = true := by
  decide +kernel

private def head93 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨93, by decide +kernel⟩

private theorem head_93_part_0 :
    (((eighthFourthChoices 57541523968855453 25364273089539473407 head93).drop 0).take 3).all (eighthFourthCheck 57541523968855453 25364273089539473407 head93) = true := by
  decide +kernel

private theorem head_93_part_1 :
    (((eighthFourthChoices 57541523968855453 25364273089539473407 head93).drop 3).take 7).all (eighthFourthCheck 57541523968855453 25364273089539473407 head93) = true := by
  decide +kernel

private theorem head_93_part_2 :
    (((eighthFourthChoices 57541523968855453 25364273089539473407 head93).drop 10).take 1).all (eighthFourthCheck 57541523968855453 25364273089539473407 head93) = true := by
  decide +kernel

private theorem head_checked93 : eighthHeadCheck 57541523968855453 25364273089539473407 head93 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523968855453 25364273089539473407 head93).drop 0).all (eighthFourthCheck 57541523968855453 25364273089539473407 head93) = true
  refine all_of_verified_fourth_slice head_93_part_0 ?_
  change ((eighthFourthChoices 57541523968855453 25364273089539473407 head93).drop 3).all (eighthFourthCheck 57541523968855453 25364273089539473407 head93) = true
  refine all_of_verified_fourth_slice head_93_part_1 ?_
  change ((eighthFourthChoices 57541523968855453 25364273089539473407 head93).drop 10).all (eighthFourthCheck 57541523968855453 25364273089539473407 head93) = true
  refine all_of_verified_fourth_slice head_93_part_2 ?_
  change ((eighthFourthChoices 57541523968855453 25364273089539473407 head93).drop 11).all (eighthFourthCheck 57541523968855453 25364273089539473407 head93) = true
  decide +kernel

private def head94 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨94, by decide +kernel⟩

private theorem head_checked94 : eighthHeadCheck 57541523968855453 25364273089539473407 head94 = true := by
  decide +kernel

theorem secondNear_suffix_slice_008 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 86).take 9).all (eighthHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked86
  · exact head_checked87
  · exact head_checked88
  · exact head_checked89
  · exact head_checked90
  · exact head_checked91
  · exact head_checked92
  · exact head_checked93
  · exact head_checked94

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
