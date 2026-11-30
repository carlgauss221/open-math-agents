import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow302 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨302, by decide +kernel⟩

private theorem seedRow302_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow302 = true := by
  decide +kernel

private def seedRow303 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨303, by decide +kernel⟩

private theorem seedRow303_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow303 = true := by
  decide +kernel

private def seedRow304 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨304, by decide +kernel⟩

private theorem seedRow304_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow304 = true := by
  decide +kernel

private def seedRow305 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨305, by decide +kernel⟩

private theorem seedRow305_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow305 = true := by
  decide +kernel

private def seedRow306 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨306, by decide +kernel⟩

private theorem seedRow306_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow306 = true := by
  decide +kernel

private def seedRow307 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨307, by decide +kernel⟩

private theorem seedRow307_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow307 = true := by
  decide +kernel

private def seedRow308 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨308, by decide +kernel⟩

private theorem seedRow308_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow308 = true := by
  decide +kernel

private def seedRow309 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨309, by decide +kernel⟩

private theorem seedRow309_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow309).drop 0).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow309) = true := by
  decide +kernel

private theorem seedRow309_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow309).drop 6).take 8).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow309) = true := by
  decide +kernel

private theorem seedRow309_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow309).drop 14).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow309) = true := by
  decide +kernel

private theorem seedRow309_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow309 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow309).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow309) = true
  refine all_of_verified_fourth_slice seedRow309_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow309).drop 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow309) = true
  refine all_of_verified_fourth_slice seedRow309_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow309).drop 14).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow309) = true
  refine all_of_verified_fourth_slice seedRow309_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow309).drop 17).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow309) = true
  decide +kernel

private def seedRow310 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨310, by decide +kernel⟩

private theorem seedRow310_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow310 = true := by
  decide +kernel

theorem firstNear_suffix_slice_062 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 302).take 9).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow302_checked
  · exact seedRow303_checked
  · exact seedRow304_checked
  · exact seedRow305_checked
  · exact seedRow306_checked
  · exact seedRow307_checked
  · exact seedRow308_checked
  · exact seedRow309_checked
  · exact seedRow310_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
