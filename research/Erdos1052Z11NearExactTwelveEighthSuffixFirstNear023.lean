import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head197 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨197, by decide +kernel⟩

private theorem head_checked197 : eighthHeadCheck 57541523965341613 25364273089539473407 head197 = true := by
  decide +kernel

private def head198 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨198, by decide +kernel⟩

private theorem head_checked198 : eighthHeadCheck 57541523965341613 25364273089539473407 head198 = true := by
  decide +kernel

private def head199 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨199, by decide +kernel⟩

private theorem head_checked199 : eighthHeadCheck 57541523965341613 25364273089539473407 head199 = true := by
  decide +kernel

private def head200 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨200, by decide +kernel⟩

private theorem head_checked200 : eighthHeadCheck 57541523965341613 25364273089539473407 head200 = true := by
  decide +kernel

private def head201 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨201, by decide +kernel⟩

private theorem head_checked201 : eighthHeadCheck 57541523965341613 25364273089539473407 head201 = true := by
  decide +kernel

private def head202 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨202, by decide +kernel⟩

private theorem head_checked202 : eighthHeadCheck 57541523965341613 25364273089539473407 head202 = true := by
  decide +kernel

private def head203 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨203, by decide +kernel⟩

private theorem head_checked203 : eighthHeadCheck 57541523965341613 25364273089539473407 head203 = true := by
  decide +kernel

private def head204 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨204, by decide +kernel⟩

private theorem head_checked204 : eighthHeadCheck 57541523965341613 25364273089539473407 head204 = true := by
  decide +kernel

private def head205 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨205, by decide +kernel⟩

private theorem head_checked205 : eighthHeadCheck 57541523965341613 25364273089539473407 head205 = true := by
  decide +kernel

private def head206 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨206, by decide +kernel⟩

private theorem head_checked206 : eighthHeadCheck 57541523965341613 25364273089539473407 head206 = true := by
  decide +kernel

private def head207 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨207, by decide +kernel⟩

private theorem head_207_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head207).drop 0).take 3).all (eighthFourthCheck 57541523965341613 25364273089539473407 head207) = true := by
  decide +kernel

private theorem head_207_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head207).drop 3).take 8).all (eighthFourthCheck 57541523965341613 25364273089539473407 head207) = true := by
  decide +kernel

private theorem head_checked207 : eighthHeadCheck 57541523965341613 25364273089539473407 head207 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head207).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head207) = true
  refine all_of_verified_fourth_slice head_207_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head207).drop 3).all (eighthFourthCheck 57541523965341613 25364273089539473407 head207) = true
  refine all_of_verified_fourth_slice head_207_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head207).drop 11).all (eighthFourthCheck 57541523965341613 25364273089539473407 head207) = true
  decide +kernel

theorem firstNear_suffix_slice_023 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 197).take 11).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked197
  · exact head_checked198
  · exact head_checked199
  · exact head_checked200
  · exact head_checked201
  · exact head_checked202
  · exact head_checked203
  · exact head_checked204
  · exact head_checked205
  · exact head_checked206
  · exact head_checked207

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
