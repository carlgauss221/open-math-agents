import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow462 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨462, by decide +kernel⟩

private theorem seedRow462_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow462).drop 0).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow462) = true := by
  decide +kernel

private theorem seedRow462_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow462).drop 5).take 8).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow462) = true := by
  decide +kernel

private theorem seedRow462_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow462).drop 13).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow462) = true := by
  decide +kernel

private theorem seedRow462_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow462 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow462).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow462) = true
  refine all_of_verified_fourth_slice seedRow462_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow462).drop 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow462) = true
  refine all_of_verified_fourth_slice seedRow462_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow462).drop 13).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow462) = true
  refine all_of_verified_fourth_slice seedRow462_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow462).drop 19).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow462) = true
  decide +kernel

private def seedRow463 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨463, by decide +kernel⟩

private theorem seedRow463_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow463).drop 0).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow463) = true := by
  decide +kernel

private theorem seedRow463_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow463).drop 5).take 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow463) = true := by
  decide +kernel

private theorem seedRow463_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow463).drop 12).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow463) = true := by
  decide +kernel

private theorem seedRow463_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow463 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow463).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow463) = true
  refine all_of_verified_fourth_slice seedRow463_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow463).drop 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow463) = true
  refine all_of_verified_fourth_slice seedRow463_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow463).drop 12).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow463) = true
  refine all_of_verified_fourth_slice seedRow463_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow463).drop 18).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow463) = true
  decide +kernel

private def seedRow464 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨464, by decide +kernel⟩

private theorem seedRow464_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow464).drop 0).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow464) = true := by
  decide +kernel

private theorem seedRow464_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow464).drop 5).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow464) = true := by
  decide +kernel

private theorem seedRow464_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow464).drop 10).take 8).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow464) = true := by
  decide +kernel

private theorem seedRow464_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow464 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow464).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow464) = true
  refine all_of_verified_fourth_slice seedRow464_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow464).drop 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow464) = true
  refine all_of_verified_fourth_slice seedRow464_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow464).drop 10).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow464) = true
  refine all_of_verified_fourth_slice seedRow464_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow464).drop 18).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow464) = true
  decide +kernel

theorem firstNear_suffix_slice_088 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 462).take 3).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow462_checked
  · exact seedRow463_checked
  · exact seedRow464_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
