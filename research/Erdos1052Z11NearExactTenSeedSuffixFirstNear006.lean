import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow24 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨24, by decide +kernel⟩

private theorem seedRow24_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow24).drop 0).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow24) = true := by
  decide +kernel

private theorem seedRow24_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow24).drop 3).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow24) = true := by
  decide +kernel

private theorem seedRow24_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow24).drop 9).take 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow24) = true := by
  decide +kernel

private theorem seedRow24_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow24 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow24).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow24) = true
  refine all_of_verified_fourth_slice seedRow24_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow24).drop 3).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow24) = true
  refine all_of_verified_fourth_slice seedRow24_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow24).drop 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow24) = true
  refine all_of_verified_fourth_slice seedRow24_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow24).drop 16).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow24) = true
  decide +kernel

private def seedRow25 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨25, by decide +kernel⟩

private theorem seedRow25_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow25 = true := by
  decide +kernel

private def seedRow26 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨26, by decide +kernel⟩

private theorem seedRow26_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow26 = true := by
  decide +kernel

private def seedRow27 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨27, by decide +kernel⟩

private theorem seedRow27_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow27 = true := by
  decide +kernel

private def seedRow28 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨28, by decide +kernel⟩

private theorem seedRow28_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow28 = true := by
  decide +kernel

private def seedRow29 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨29, by decide +kernel⟩

private theorem seedRow29_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow29 = true := by
  decide +kernel

private def seedRow30 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨30, by decide +kernel⟩

private theorem seedRow30_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow30 = true := by
  decide +kernel

private def seedRow31 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨31, by decide +kernel⟩

private theorem seedRow31_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow31 = true := by
  decide +kernel

private def seedRow32 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨32, by decide +kernel⟩

private theorem seedRow32_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow32 = true := by
  decide +kernel

private def seedRow33 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨33, by decide +kernel⟩

private theorem seedRow33_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow33 = true := by
  decide +kernel

theorem firstNear_suffix_slice_006 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 24).take 10).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow24_checked
  · exact seedRow25_checked
  · exact seedRow26_checked
  · exact seedRow27_checked
  · exact seedRow28_checked
  · exact seedRow29_checked
  · exact seedRow30_checked
  · exact seedRow31_checked
  · exact seedRow32_checked
  · exact seedRow33_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
