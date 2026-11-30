import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedHeadRows all_of_verified_fourth_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def head453 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨453, by decide +kernel⟩

private theorem head_checked453 : eighthHeadCheck 57541523965341613 25364273089539473407 head453 = true := by
  decide +kernel

private def head454 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨454, by decide +kernel⟩

private theorem head_checked454 : eighthHeadCheck 57541523965341613 25364273089539473407 head454 = true := by
  decide +kernel

private def head455 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨455, by decide +kernel⟩

private theorem head_checked455 : eighthHeadCheck 57541523965341613 25364273089539473407 head455 = true := by
  decide +kernel

private def head456 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨456, by decide +kernel⟩

private theorem head_checked456 : eighthHeadCheck 57541523965341613 25364273089539473407 head456 = true := by
  decide +kernel

private def head457 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨457, by decide +kernel⟩

private theorem head_checked457 : eighthHeadCheck 57541523965341613 25364273089539473407 head457 = true := by
  decide +kernel

private def head458 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨458, by decide +kernel⟩

private theorem head_checked458 : eighthHeadCheck 57541523965341613 25364273089539473407 head458 = true := by
  decide +kernel

private def head459 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨459, by decide +kernel⟩

private theorem head_checked459 : eighthHeadCheck 57541523965341613 25364273089539473407 head459 = true := by
  decide +kernel

private def head460 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨460, by decide +kernel⟩

private theorem head_checked460 : eighthHeadCheck 57541523965341613 25364273089539473407 head460 = true := by
  decide +kernel

private def head461 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨461, by decide +kernel⟩

private theorem head_checked461 : eighthHeadCheck 57541523965341613 25364273089539473407 head461 = true := by
  decide +kernel

private def head462 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨462, by decide +kernel⟩

private theorem head_462_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head462).drop 0).take 7).all (eighthFourthCheck 57541523965341613 25364273089539473407 head462) = true := by
  decide +kernel

private theorem head_462_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head462).drop 7).take 7).all (eighthFourthCheck 57541523965341613 25364273089539473407 head462) = true := by
  decide +kernel

private theorem head_checked462 : eighthHeadCheck 57541523965341613 25364273089539473407 head462 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head462).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head462) = true
  refine all_of_verified_fourth_slice head_462_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head462).drop 7).all (eighthFourthCheck 57541523965341613 25364273089539473407 head462) = true
  refine all_of_verified_fourth_slice head_462_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head462).drop 14).all (eighthFourthCheck 57541523965341613 25364273089539473407 head462) = true
  decide +kernel

private def head463 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨463, by decide +kernel⟩

private theorem head_463_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head463).drop 0).take 5).all (eighthFourthCheck 57541523965341613 25364273089539473407 head463) = true := by
  decide +kernel

private theorem head_463_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head463).drop 5).take 7).all (eighthFourthCheck 57541523965341613 25364273089539473407 head463) = true := by
  decide +kernel

private theorem head_463_part_2 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head463).drop 12).take 2).all (eighthFourthCheck 57541523965341613 25364273089539473407 head463) = true := by
  decide +kernel

private theorem head_checked463 : eighthHeadCheck 57541523965341613 25364273089539473407 head463 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head463).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head463) = true
  refine all_of_verified_fourth_slice head_463_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head463).drop 5).all (eighthFourthCheck 57541523965341613 25364273089539473407 head463) = true
  refine all_of_verified_fourth_slice head_463_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head463).drop 12).all (eighthFourthCheck 57541523965341613 25364273089539473407 head463) = true
  refine all_of_verified_fourth_slice head_463_part_2 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head463).drop 14).all (eighthFourthCheck 57541523965341613 25364273089539473407 head463) = true
  decide +kernel

private def head464 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨464, by decide +kernel⟩

private theorem head_464_part_0 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head464).drop 0).take 6).all (eighthFourthCheck 57541523965341613 25364273089539473407 head464) = true := by
  decide +kernel

private theorem head_464_part_1 :
    (((eighthFourthChoices 57541523965341613 25364273089539473407 head464).drop 6).take 9).all (eighthFourthCheck 57541523965341613 25364273089539473407 head464) = true := by
  decide +kernel

private theorem head_checked464 : eighthHeadCheck 57541523965341613 25364273089539473407 head464 = true := by
  unfold eighthHeadCheck
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head464).drop 0).all (eighthFourthCheck 57541523965341613 25364273089539473407 head464) = true
  refine all_of_verified_fourth_slice head_464_part_0 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head464).drop 6).all (eighthFourthCheck 57541523965341613 25364273089539473407 head464) = true
  refine all_of_verified_fourth_slice head_464_part_1 ?_
  change ((eighthFourthChoices 57541523965341613 25364273089539473407 head464).drop 15).all (eighthFourthCheck 57541523965341613 25364273089539473407 head464) = true
  decide +kernel

theorem firstNear_suffix_slice_049 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 453).take 12).all (eighthHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact head_checked453
  · exact head_checked454
  · exact head_checked455
  · exact head_checked456
  · exact head_checked457
  · exact head_checked458
  · exact head_checked459
  · exact head_checked460
  · exact head_checked461
  · exact head_checked462
  · exact head_checked463
  · exact head_checked464

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
