import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow313 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨313, by decide +kernel⟩

private theorem seedRow313_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow313).drop 0).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow313) = true := by
  decide +kernel

private theorem seedRow313_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow313).drop 3).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow313) = true := by
  decide +kernel

private theorem seedRow313_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow313).drop 6).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow313) = true := by
  decide +kernel

private theorem seedRow313_part3 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow313).drop 12).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow313) = true := by
  decide +kernel

private theorem seedRow313_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow313 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow313).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow313) = true
  refine all_of_verified_fourth_slice seedRow313_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow313).drop 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow313) = true
  refine all_of_verified_fourth_slice seedRow313_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow313).drop 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow313) = true
  refine all_of_verified_fourth_slice seedRow313_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow313).drop 12).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow313) = true
  refine all_of_verified_fourth_slice seedRow313_part3 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow313).drop 17).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow313) = true
  decide +kernel

private def seedRow314 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨314, by decide +kernel⟩

private theorem seedRow314_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow314).drop 0).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow314) = true := by
  decide +kernel

private theorem seedRow314_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow314).drop 3).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow314) = true := by
  decide +kernel

private theorem seedRow314_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow314).drop 9).take 8).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow314) = true := by
  decide +kernel

private theorem seedRow314_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow314 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow314).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow314) = true
  refine all_of_verified_fourth_slice seedRow314_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow314).drop 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow314) = true
  refine all_of_verified_fourth_slice seedRow314_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow314).drop 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow314) = true
  refine all_of_verified_fourth_slice seedRow314_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow314).drop 17).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow314) = true
  decide +kernel

theorem firstNear_suffix_slice_064 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 313).take 2).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow313_checked
  · exact seedRow314_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
