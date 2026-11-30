import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow151 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨151, by decide +kernel⟩

private theorem seedRow151_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow151).drop 0).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow151) = true := by
  decide +kernel

private theorem seedRow151_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow151).drop 3).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow151) = true := by
  decide +kernel

private theorem seedRow151_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow151).drop 7).take 8).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow151) = true := by
  decide +kernel

private theorem seedRow151_part3 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow151).drop 15).take 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow151) = true := by
  decide +kernel

private theorem seedRow151_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow151 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow151).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow151) = true
  refine all_of_verified_fourth_slice seedRow151_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow151).drop 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow151) = true
  refine all_of_verified_fourth_slice seedRow151_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow151).drop 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow151) = true
  refine all_of_verified_fourth_slice seedRow151_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow151).drop 15).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow151) = true
  refine all_of_verified_fourth_slice seedRow151_part3 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow151).drop 17).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow151) = true
  decide +kernel

private def seedRow152 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨152, by decide +kernel⟩

private theorem seedRow152_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow152).drop 0).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow152) = true := by
  decide +kernel

private theorem seedRow152_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow152).drop 3).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow152) = true := by
  decide +kernel

private theorem seedRow152_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow152).drop 7).take 8).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow152) = true := by
  decide +kernel

private theorem seedRow152_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow152 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow152).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow152) = true
  refine all_of_verified_fourth_slice seedRow152_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow152).drop 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow152) = true
  refine all_of_verified_fourth_slice seedRow152_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow152).drop 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow152) = true
  refine all_of_verified_fourth_slice seedRow152_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow152).drop 15).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow152) = true
  decide +kernel

theorem firstNear_suffix_slice_033 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 151).take 2).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow151_checked
  · exact seedRow152_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
