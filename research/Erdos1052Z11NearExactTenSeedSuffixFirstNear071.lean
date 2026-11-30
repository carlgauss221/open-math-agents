import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow343 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨343, by decide +kernel⟩

private theorem seedRow343_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow343).drop 0).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow343) = true := by
  decide +kernel

private theorem seedRow343_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow343).drop 6).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow343) = true := by
  decide +kernel

private theorem seedRow343_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow343).drop 9).take 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow343) = true := by
  decide +kernel

private theorem seedRow343_part3 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow343).drop 18).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow343) = true := by
  decide +kernel

private theorem seedRow343_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow343 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow343).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow343) = true
  refine all_of_verified_fourth_slice seedRow343_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow343).drop 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow343) = true
  refine all_of_verified_fourth_slice seedRow343_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow343).drop 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow343) = true
  refine all_of_verified_fourth_slice seedRow343_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow343).drop 18).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow343) = true
  refine all_of_verified_fourth_slice seedRow343_part3 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow343).drop 21).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow343) = true
  decide +kernel

private def seedRow344 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨344, by decide +kernel⟩

private theorem seedRow344_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow344).drop 0).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow344) = true := by
  decide +kernel

private theorem seedRow344_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow344).drop 6).take 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow344) = true := by
  decide +kernel

private theorem seedRow344_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow344).drop 13).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow344) = true := by
  decide +kernel

private theorem seedRow344_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow344 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow344).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow344) = true
  refine all_of_verified_fourth_slice seedRow344_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow344).drop 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow344) = true
  refine all_of_verified_fourth_slice seedRow344_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow344).drop 13).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow344) = true
  refine all_of_verified_fourth_slice seedRow344_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow344).drop 16).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow344) = true
  decide +kernel

private def seedRow345 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨345, by decide +kernel⟩

private theorem seedRow345_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow345).drop 0).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow345) = true := by
  decide +kernel

private theorem seedRow345_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow345).drop 4).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow345) = true := by
  decide +kernel

private theorem seedRow345_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow345).drop 9).take 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow345) = true := by
  decide +kernel

private theorem seedRow345_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow345 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow345).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow345) = true
  refine all_of_verified_fourth_slice seedRow345_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow345).drop 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow345) = true
  refine all_of_verified_fourth_slice seedRow345_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow345).drop 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow345) = true
  refine all_of_verified_fourth_slice seedRow345_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow345).drop 16).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow345) = true
  decide +kernel

theorem firstNear_suffix_slice_071 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 343).take 3).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow343_checked
  · exact seedRow344_checked
  · exact seedRow345_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
