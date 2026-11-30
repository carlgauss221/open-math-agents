import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head319 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨319, by decide +kernel⟩

private theorem head_checked319 : eighthHeadCheck 57541523965341613 25364273089539473407 head319 = true := by
  decide +kernel

private def head320 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨320, by decide +kernel⟩

private theorem head_checked320 : eighthHeadCheck 57541523965341613 25364273089539473407 head320 = true := by
  decide +kernel

private def head321 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨321, by decide +kernel⟩

private theorem head_checked321 : eighthHeadCheck 57541523965341613 25364273089539473407 head321 = true := by
  decide +kernel

private def head322 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨322, by decide +kernel⟩

private theorem head_checked322 : eighthHeadCheck 57541523965341613 25364273089539473407 head322 = true := by
  decide +kernel

private def head323 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨323, by decide +kernel⟩

private theorem head_checked323 : eighthHeadCheck 57541523965341613 25364273089539473407 head323 = true := by
  decide +kernel

private def head324 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨324, by decide +kernel⟩

private theorem head_checked324 : eighthHeadCheck 57541523965341613 25364273089539473407 head324 = true := by
  decide +kernel

private def head325 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨325, by decide +kernel⟩

private theorem head_checked325 : eighthHeadCheck 57541523965341613 25364273089539473407 head325 = true := by
  decide +kernel

private def head326 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨326, by decide +kernel⟩

private theorem head_checked326 : eighthHeadCheck 57541523965341613 25364273089539473407 head326 = true := by
  decide +kernel

private def head327 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨327, by decide +kernel⟩

private theorem head_327_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head327).drop 0).take 4).all (eighthFourthCheck 57541523965341613 25364273089539473407 head327) = true := by
  decide +kernel

private theorem head_327_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head327).drop 4).take 8).all (eighthFourthCheck 57541523965341613 25364273089539473407 head327) = true := by
  decide +kernel

private theorem head_checked327 : eighthHeadCheck 57541523965341613 25364273089539473407 head327 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head327).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head327) = true
  refine all_of_verified_fourth_slice head_327_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head327).drop 4).all (eighthFourthCheck 57541523965341613 25364273089539473407 head327) = true
  refine all_of_verified_fourth_slice head_327_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head327).drop 12).all (eighthFourthCheck 57541523965341613 25364273089539473407 head327) = true
  decide +kernel

private def head328 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨328, by decide +kernel⟩

private theorem head_checked328 : eighthHeadCheck 57541523965341613 25364273089539473407 head328 = true := by
  decide +kernel

theorem firstNear_suffix_slice_036 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 319).take 10).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked319
  · exact head_checked320
  · exact head_checked321
  · exact head_checked322
  · exact head_checked323
  · exact head_checked324
  · exact head_checked325
  · exact head_checked326
  · exact head_checked327
  · exact head_checked328

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
