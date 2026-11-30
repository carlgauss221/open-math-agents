import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head182 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨182, by decide +kernel⟩

private theorem head_182_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head182).drop 0).take 5).all (eighthFourthCheck 57541523965341613 25364273089539473407 head182) = true := by
  decide +kernel

private theorem head_182_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head182).drop 5).take 7).all (eighthFourthCheck 57541523965341613 25364273089539473407 head182) = true := by
  decide +kernel

private theorem head_checked182 : eighthHeadCheck 57541523965341613 25364273089539473407 head182 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head182).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head182) = true
  refine all_of_verified_fourth_slice head_182_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head182).drop 5).all (eighthFourthCheck 57541523965341613 25364273089539473407 head182) = true
  refine all_of_verified_fourth_slice head_182_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head182).drop 12).all (eighthFourthCheck 57541523965341613 25364273089539473407 head182) = true
  decide +kernel

private def head183 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨183, by decide +kernel⟩

private theorem head_checked183 : eighthHeadCheck 57541523965341613 25364273089539473407 head183 = true := by
  decide +kernel

private def head184 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨184, by decide +kernel⟩

private theorem head_checked184 : eighthHeadCheck 57541523965341613 25364273089539473407 head184 = true := by
  decide +kernel

private def head185 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨185, by decide +kernel⟩

private theorem head_checked185 : eighthHeadCheck 57541523965341613 25364273089539473407 head185 = true := by
  decide +kernel

private def head186 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨186, by decide +kernel⟩

private theorem head_checked186 : eighthHeadCheck 57541523965341613 25364273089539473407 head186 = true := by
  decide +kernel

private def head187 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨187, by decide +kernel⟩

private theorem head_checked187 : eighthHeadCheck 57541523965341613 25364273089539473407 head187 = true := by
  decide +kernel

private def head188 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨188, by decide +kernel⟩

private theorem head_checked188 : eighthHeadCheck 57541523965341613 25364273089539473407 head188 = true := by
  decide +kernel

private def head189 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨189, by decide +kernel⟩

private theorem head_checked189 : eighthHeadCheck 57541523965341613 25364273089539473407 head189 = true := by
  decide +kernel

private def head190 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨190, by decide +kernel⟩

private theorem head_checked190 : eighthHeadCheck 57541523965341613 25364273089539473407 head190 = true := by
  decide +kernel

private def head191 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨191, by decide +kernel⟩

private theorem head_checked191 : eighthHeadCheck 57541523965341613 25364273089539473407 head191 = true := by
  decide +kernel

theorem firstNear_suffix_slice_021 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 182).take 10).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked182
  · exact head_checked183
  · exact head_checked184
  · exact head_checked185
  · exact head_checked186
  · exact head_checked187
  · exact head_checked188
  · exact head_checked189
  · exact head_checked190
  · exact head_checked191

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
