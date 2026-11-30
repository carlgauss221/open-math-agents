import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head255 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨255, by decide +kernel⟩

private theorem head_checked255 : eighthHeadCheck 57541523965341613 40509232342592651263 head255 = true := by
  decide +kernel

private def head256 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨256, by decide +kernel⟩

private theorem head_256_part_0 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head256).drop 0).take 4).all (eighthFourthCheck 57541523965341613 40509232342592651263 head256) = true := by
  decide +kernel

private theorem head_256_part_1 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head256).drop 4).take 4).all (eighthFourthCheck 57541523965341613 40509232342592651263 head256) = true := by
  decide +kernel

private theorem head_256_part_2 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head256).drop 8).take 6).all (eighthFourthCheck 57541523965341613 40509232342592651263 head256) = true := by
  decide +kernel

private theorem head_256_part_3 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head256).drop 14).take 2).all (eighthFourthCheck 57541523965341613 40509232342592651263 head256) = true := by
  decide +kernel

private theorem head_checked256 : eighthHeadCheck 57541523965341613 40509232342592651263 head256 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head256).drop 0).all (eighthFourthCheck 57541523965341613 40509232342592651263 head256) = true
  refine all_of_verified_fourth_slice head_256_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head256).drop 4).all (eighthFourthCheck 57541523965341613 40509232342592651263 head256) = true
  refine all_of_verified_fourth_slice head_256_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head256).drop 8).all (eighthFourthCheck 57541523965341613 40509232342592651263 head256) = true
  refine all_of_verified_fourth_slice head_256_part_2 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head256).drop 14).all (eighthFourthCheck 57541523965341613 40509232342592651263 head256) = true
  refine all_of_verified_fourth_slice head_256_part_3 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head256).drop 16).all (eighthFourthCheck 57541523965341613 40509232342592651263 head256) = true
  decide +kernel

private def head257 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨257, by decide +kernel⟩

private theorem head_257_part_0 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head257).drop 0).take 5).all (eighthFourthCheck 57541523965341613 40509232342592651263 head257) = true := by
  decide +kernel

private theorem head_257_part_1 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head257).drop 5).take 6).all (eighthFourthCheck 57541523965341613 40509232342592651263 head257) = true := by
  decide +kernel

private theorem head_257_part_2 :
    (((eighthFourthChoices 57541523965341613 40509232342592651263 head257).drop 11).take 1).all (eighthFourthCheck 57541523965341613 40509232342592651263 head257) = true := by
  decide +kernel

private theorem head_checked257 : eighthHeadCheck 57541523965341613 40509232342592651263 head257 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head257).drop 0).all (eighthFourthCheck 57541523965341613 40509232342592651263 head257) = true
  refine all_of_verified_fourth_slice head_257_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head257).drop 5).all (eighthFourthCheck 57541523965341613 40509232342592651263 head257) = true
  refine all_of_verified_fourth_slice head_257_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head257).drop 11).all (eighthFourthCheck 57541523965341613 40509232342592651263 head257) = true
  refine all_of_verified_fourth_slice head_257_part_2 ?_
  change ((eighthFourthChoices 57541523965341613 40509232342592651263 head257).drop 12).all (eighthFourthCheck 57541523965341613 40509232342592651263 head257) = true
  decide +kernel

private def head258 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨258, by decide +kernel⟩

private theorem head_checked258 : eighthHeadCheck 57541523965341613 40509232342592651263 head258 = true := by
  decide +kernel

theorem firstFarther_suffix_slice_027 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 255).take 4).all (eighthHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked255
  · exact head_checked256
  · exact head_checked257
  · exact head_checked258

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
