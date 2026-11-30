import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head298 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨298, by decide +kernel⟩

private theorem head_checked298 : eighthHeadCheck 57541523965341613 25364273089539473407 head298 = true := by
  decide +kernel

private def head299 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨299, by decide +kernel⟩

private theorem head_checked299 : eighthHeadCheck 57541523965341613 25364273089539473407 head299 = true := by
  decide +kernel

private def head300 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨300, by decide +kernel⟩

private theorem head_300_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head300).drop 0).take 6).all (eighthFourthCheck 57541523965341613 25364273089539473407 head300) = true := by
  decide +kernel

private theorem head_300_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head300).drop 6).take 6).all (eighthFourthCheck 57541523965341613 25364273089539473407 head300) = true := by
  decide +kernel

private theorem head_checked300 : eighthHeadCheck 57541523965341613 25364273089539473407 head300 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head300).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head300) = true
  refine all_of_verified_fourth_slice head_300_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head300).drop 6).all (eighthFourthCheck 57541523965341613 25364273089539473407 head300) = true
  refine all_of_verified_fourth_slice head_300_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head300).drop 12).all (eighthFourthCheck 57541523965341613 25364273089539473407 head300) = true
  decide +kernel

private def head301 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨301, by decide +kernel⟩

private theorem head_checked301 : eighthHeadCheck 57541523965341613 25364273089539473407 head301 = true := by
  decide +kernel

private def head302 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨302, by decide +kernel⟩

private theorem head_checked302 : eighthHeadCheck 57541523965341613 25364273089539473407 head302 = true := by
  decide +kernel

private def head303 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨303, by decide +kernel⟩

private theorem head_checked303 : eighthHeadCheck 57541523965341613 25364273089539473407 head303 = true := by
  decide +kernel

private def head304 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨304, by decide +kernel⟩

private theorem head_checked304 : eighthHeadCheck 57541523965341613 25364273089539473407 head304 = true := by
  decide +kernel

private def head305 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨305, by decide +kernel⟩

private theorem head_checked305 : eighthHeadCheck 57541523965341613 25364273089539473407 head305 = true := by
  decide +kernel

private def head306 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨306, by decide +kernel⟩

private theorem head_checked306 : eighthHeadCheck 57541523965341613 25364273089539473407 head306 = true := by
  decide +kernel

private def head307 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨307, by decide +kernel⟩

private theorem head_checked307 : eighthHeadCheck 57541523965341613 25364273089539473407 head307 = true := by
  decide +kernel

theorem firstNear_suffix_slice_033 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 298).take 10).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked298
  · exact head_checked299
  · exact head_checked300
  · exact head_checked301
  · exact head_checked302
  · exact head_checked303
  · exact head_checked304
  · exact head_checked305
  · exact head_checked306
  · exact head_checked307

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
