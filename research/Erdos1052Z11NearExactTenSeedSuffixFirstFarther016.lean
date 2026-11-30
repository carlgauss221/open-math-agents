import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow80 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨80, by decide +kernel⟩

private theorem seedRow80_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow80 = true := by
  decide +kernel

private def seedRow81 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨81, by decide +kernel⟩

private theorem seedRow81_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow81 = true := by
  decide +kernel

private def seedRow82 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨82, by decide +kernel⟩

private theorem seedRow82_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow82 = true := by
  decide +kernel

private def seedRow83 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨83, by decide +kernel⟩

private theorem seedRow83_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow83 = true := by
  decide +kernel

private def seedRow84 : SeedHeadRow :=
  (seedHeadRows 57541523965341613 40509232342592651263).get ⟨84, by decide +kernel⟩

private theorem seedRow84_part0 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow84).drop 0).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow84) = true := by
  decide +kernel

private theorem seedRow84_part1 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow84).drop 3).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow84) = true := by
  decide +kernel

private theorem seedRow84_part2 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow84).drop 6).take 5).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow84) = true := by
  decide +kernel

private theorem seedRow84_part3 :
    (((seedFourthList 57541523965341613 40509232342592651263 seedRow84).drop 11).take 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow84) = true := by
  decide +kernel

private theorem seedRow84_checked : fullHeadCheck 57541523965341613 40509232342592651263 seedRow84 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow84).drop 0).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow84) = true
  refine all_of_verified_fourth_slice seedRow84_part0 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow84).drop 3).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow84) = true
  refine all_of_verified_fourth_slice seedRow84_part1 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow84).drop 6).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow84) = true
  refine all_of_verified_fourth_slice seedRow84_part2 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow84).drop 11).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow84) = true
  refine all_of_verified_fourth_slice seedRow84_part3 ?_
  change ((seedFourthList 57541523965341613 40509232342592651263 seedRow84).drop 14).all (seedFourthTest 57541523965341613 40509232342592651263 seedRow84) = true
  decide +kernel

theorem firstFarther_suffix_slice_016 :
    (((seedHeadRows 57541523965341613 40509232342592651263).drop 80).take 5).all (fullHeadCheck 57541523965341613 40509232342592651263) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow80_checked
  · exact seedRow81_checked
  · exact seedRow82_checked
  · exact seedRow83_checked
  · exact seedRow84_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
