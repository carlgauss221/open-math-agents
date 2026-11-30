import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow142 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨142, by decide +kernel⟩

private theorem seedRow142_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow142).drop 0).take 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow142) = true := by
  decide +kernel

private theorem seedRow142_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow142).drop 2).take 7).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow142) = true := by
  decide +kernel

private theorem seedRow142_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 seedRow142).drop 9).take 6).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow142) = true := by
  decide +kernel

private theorem seedRow142_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow142 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow142).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow142) = true
  refine all_of_verified_fourth_slice seedRow142_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow142).drop 2).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow142) = true
  refine all_of_verified_fourth_slice seedRow142_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow142).drop 9).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow142) = true
  refine all_of_verified_fourth_slice seedRow142_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 seedRow142).drop 15).all (seedFourthTest 57541523965341613 25364273089539473407 seedRow142) = true
  decide +kernel

private def seedRow143 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨143, by decide +kernel⟩

private theorem seedRow143_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow143 = true := by
  decide +kernel

private def seedRow144 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨144, by decide +kernel⟩

private theorem seedRow144_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow144 = true := by
  decide +kernel

private def seedRow145 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨145, by decide +kernel⟩

private theorem seedRow145_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow145 = true := by
  decide +kernel

private def seedRow146 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨146, by decide +kernel⟩

private theorem seedRow146_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow146 = true := by
  decide +kernel

private def seedRow147 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨147, by decide +kernel⟩

private theorem seedRow147_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow147 = true := by
  decide +kernel

private def seedRow148 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 25364273089539473407).get ⟨148, by decide +kernel⟩

private theorem seedRow148_checked : fullHeadCheck 57541523965341613 25364273089539473407 seedRow148 = true := by
  decide +kernel

theorem firstNear_suffix_slice_030 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 142).take 7).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow142_checked
  · exact seedRow143_checked
  · exact seedRow144_checked
  · exact seedRow145_checked
  · exact seedRow146_checked
  · exact seedRow147_checked
  · exact seedRow148_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
