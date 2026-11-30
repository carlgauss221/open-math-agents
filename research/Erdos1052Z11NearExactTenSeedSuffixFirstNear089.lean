import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow465 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨465, by decide +kernel⟩

private theorem seedRow465_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow465 = true := by
  decide +kernel

private def seedRow466 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨466, by decide +kernel⟩

private theorem seedRow466_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow466).drop 0).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow466) = true := by
  decide +kernel

private theorem seedRow466_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow466).drop 3).take 10).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow466) = true := by
  decide +kernel

private theorem seedRow466_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow466).drop 13).take 1).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow466) = true := by
  decide +kernel

private theorem seedRow466_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow466 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow466).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow466) = true
  refine all_of_verified_fourth_slice seedRow466_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow466).drop 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow466) = true
  refine all_of_verified_fourth_slice seedRow466_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow466).drop 13).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow466) = true
  refine all_of_verified_fourth_slice seedRow466_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow466).drop 14).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow466) = true
  decide +kernel

private def seedRow467 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨467, by decide +kernel⟩

private theorem seedRow467_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow467 = true := by
  decide +kernel

private def seedRow468 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨468, by decide +kernel⟩

private theorem seedRow468_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow468 = true := by
  decide +kernel

private def seedRow469 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨469, by decide +kernel⟩

private theorem seedRow469_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow469 = true := by
  decide +kernel

private def seedRow470 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨470, by decide +kernel⟩

private theorem seedRow470_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow470 = true := by
  decide +kernel

private def seedRow471 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨471, by decide +kernel⟩

private theorem seedRow471_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow471 = true := by
  decide +kernel

theorem firstNear_suffix_slice_089 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 465).take 7).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow465_checked
  · exact seedRow466_checked
  · exact seedRow467_checked
  · exact seedRow468_checked
  · exact seedRow469_checked
  · exact seedRow470_checked
  · exact seedRow471_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
