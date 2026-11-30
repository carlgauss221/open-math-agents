import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow129 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨129, by decide +kernel⟩

private theorem seedRow129_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow129).drop 0).take 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow129) = true := by
  decide +kernel

private theorem seedRow129_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow129).drop 2).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow129) = true := by
  decide +kernel

private theorem seedRow129_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow129).drop 5).take 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow129) = true := by
  decide +kernel

private theorem seedRow129_part3 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow129).drop 12).take 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow129) = true := by
  decide +kernel

private theorem seedRow129_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow129 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow129).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow129) = true
  refine all_of_verified_fourth_slice seedRow129_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow129).drop 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow129) = true
  refine all_of_verified_fourth_slice seedRow129_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow129).drop 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow129) = true
  refine all_of_verified_fourth_slice seedRow129_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow129).drop 12).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow129) = true
  refine all_of_verified_fourth_slice seedRow129_part3 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow129).drop 16).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow129) = true
  decide +kernel

private def seedRow130 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨130, by decide +kernel⟩

private theorem seedRow130_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow130).drop 0).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow130) = true := by
  decide +kernel

private theorem seedRow130_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow130).drop 5).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow130) = true := by
  decide +kernel

private theorem seedRow130_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow130).drop 11).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow130) = true := by
  decide +kernel

private theorem seedRow130_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow130 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow130).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow130) = true
  refine all_of_verified_fourth_slice seedRow130_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow130).drop 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow130) = true
  refine all_of_verified_fourth_slice seedRow130_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow130).drop 11).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow130) = true
  refine all_of_verified_fourth_slice seedRow130_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow130).drop 16).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow130) = true
  decide +kernel

theorem firstNear_suffix_slice_026 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 129).take 2).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow129_checked
  · exact seedRow130_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
