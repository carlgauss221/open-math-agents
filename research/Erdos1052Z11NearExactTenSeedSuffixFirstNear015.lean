import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow73 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨73, by decide +kernel⟩

private theorem seedRow73_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow73 = true := by
  decide +kernel

private def seedRow74 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨74, by decide +kernel⟩

private theorem seedRow74_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow74 = true := by
  decide +kernel

private def seedRow75 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨75, by decide +kernel⟩

private theorem seedRow75_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow75 = true := by
  decide +kernel

private def seedRow76 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨76, by decide +kernel⟩

private theorem seedRow76_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow76 = true := by
  decide +kernel

private def seedRow77 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨77, by decide +kernel⟩

private theorem seedRow77_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow77).drop 0).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow77) = true := by
  decide +kernel

private theorem seedRow77_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow77).drop 3).take 1).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow77) = true := by
  decide +kernel

private theorem seedRow77_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow77).drop 4).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow77) = true := by
  decide +kernel

private theorem seedRow77_part3 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow77).drop 7).take 5).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow77) = true := by
  decide +kernel

private theorem seedRow77_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow77 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow77).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow77) = true
  refine all_of_verified_fourth_slice seedRow77_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow77).drop 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow77) = true
  refine all_of_verified_fourth_slice seedRow77_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow77).drop 4).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow77) = true
  refine all_of_verified_fourth_slice seedRow77_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow77).drop 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow77) = true
  refine all_of_verified_fourth_slice seedRow77_part3 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow77).drop 12).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow77) = true
  decide +kernel

theorem firstNear_suffix_slice_015 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 73).take 5).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow73_checked
  · exact seedRow74_checked
  · exact seedRow75_checked
  · exact seedRow76_checked
  · exact seedRow77_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
