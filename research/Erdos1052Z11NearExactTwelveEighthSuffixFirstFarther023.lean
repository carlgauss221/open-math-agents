import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head214 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨214, by decide +kernel⟩

private theorem head_214_part_0 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head214).drop 0).take 5).all (eighthFourthCheck 57541523965341613 40509232342592651263 head214) = true := by
  decide +kernel

private theorem head_214_part_1 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head214).drop 5).take 4).all (eighthFourthCheck 57541523965341613 40509232342592651263 head214) = true := by
  decide +kernel

private theorem head_214_part_2 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head214).drop 9).take 7).all (eighthFourthCheck 57541523965341613 40509232342592651263 head214) = true := by
  decide +kernel

private theorem head_214_part_3 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head214).drop 16).take 1).all (eighthFourthCheck 57541523965341613 40509232342592651263 head214) = true := by
  decide +kernel

private theorem head_checked214 : eighthHeadCheck 57541523965341613 40509232342592651263 head214 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head214).drop 0).all (eighthFourthCheck 57541523965341613 40509232342592651263 head214) = true
  refine all_of_verified_fourth_slice head_214_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head214).drop 5).all (eighthFourthCheck 57541523965341613 40509232342592651263 head214) = true
  refine all_of_verified_fourth_slice head_214_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head214).drop 9).all (eighthFourthCheck 57541523965341613 40509232342592651263 head214) = true
  refine all_of_verified_fourth_slice head_214_part_2 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head214).drop 16).all (eighthFourthCheck 57541523965341613 40509232342592651263 head214) = true
  refine all_of_verified_fourth_slice head_214_part_3 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head214).drop 17).all (eighthFourthCheck 57541523965341613 40509232342592651263 head214) = true
  decide +kernel

private def head215 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨215, by decide +kernel⟩

private theorem head_checked215 : eighthHeadCheck 57541523965341613 40509232342592651263 head215 = true := by
  decide +kernel

private def head216 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨216, by decide +kernel⟩

private theorem head_checked216 : eighthHeadCheck 57541523965341613 40509232342592651263 head216 = true := by
  decide +kernel

private def head217 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨217, by decide +kernel⟩

private theorem head_checked217 : eighthHeadCheck 57541523965341613 40509232342592651263 head217 = true := by
  decide +kernel

private def head218 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨218, by decide +kernel⟩

private theorem head_checked218 : eighthHeadCheck 57541523965341613 40509232342592651263 head218 = true := by
  decide +kernel

private def head219 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨219, by decide +kernel⟩

private theorem head_checked219 : eighthHeadCheck 57541523965341613 40509232342592651263 head219 = true := by
  decide +kernel

theorem firstFarther_suffix_slice_023 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 214).take 6).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked214
  · exact head_checked215
  · exact head_checked216
  · exact head_checked217
  · exact head_checked218
  · exact head_checked219

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
