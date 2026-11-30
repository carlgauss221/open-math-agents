import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow409 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨409, by decide +kernel⟩

private theorem seedRow409_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow409).drop 0).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow409) = true := by
  decide +kernel

private theorem seedRow409_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow409).drop 4).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow409) = true := by
  decide +kernel

private theorem seedRow409_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow409).drop 9).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow409) = true := by
  decide +kernel

private theorem seedRow409_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow409 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow409).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow409) = true
  refine all_of_verified_fourth_slice seedRow409_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow409).drop 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow409) = true
  refine all_of_verified_fourth_slice seedRow409_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow409).drop 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow409) = true
  refine all_of_verified_fourth_slice seedRow409_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow409).drop 15).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow409) = true
  decide +kernel

private def seedRow410 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨410, by decide +kernel⟩

private theorem seedRow410_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow410).drop 0).take 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow410) = true := by
  decide +kernel

private theorem seedRow410_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow410).drop 2).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow410) = true := by
  decide +kernel

private theorem seedRow410_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow410).drop 6).take 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow410) = true := by
  decide +kernel

private theorem seedRow410_part3 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow410).drop 15).take 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow410) = true := by
  decide +kernel

private theorem seedRow410_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow410 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow410).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow410) = true
  refine all_of_verified_fourth_slice seedRow410_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow410).drop 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow410) = true
  refine all_of_verified_fourth_slice seedRow410_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow410).drop 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow410) = true
  refine all_of_verified_fourth_slice seedRow410_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow410).drop 15).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow410) = true
  refine all_of_verified_fourth_slice seedRow410_part3 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow410).drop 17).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow410) = true
  decide +kernel

private def seedRow411 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨411, by decide +kernel⟩

private theorem seedRow411_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow411 = true := by
  decide +kernel

theorem firstNear_suffix_slice_082 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 409).take 3).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow409_checked
  · exact seedRow410_checked
  · exact seedRow411_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
