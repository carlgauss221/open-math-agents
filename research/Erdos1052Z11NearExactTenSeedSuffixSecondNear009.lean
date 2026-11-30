import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow52 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨52, by decide +kernel⟩

private theorem seedRow52_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow52).drop 0).take 4).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow52) = true := by
  decide +kernel

private theorem seedRow52_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow52).drop 4).take 8).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow52) = true := by
  decide +kernel

private theorem seedRow52_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow52 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow52).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow52) = true
  refine all_of_verified_fourth_slice seedRow52_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow52).drop 4).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow52) = true
  refine all_of_verified_fourth_slice seedRow52_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow52).drop 12).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow52) = true
  decide +kernel

private def seedRow53 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨53, by decide +kernel⟩

private theorem seedRow53_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow53 = true := by
  decide +kernel

private def seedRow54 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨54, by decide +kernel⟩

private theorem seedRow54_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow54 = true := by
  decide +kernel

private def seedRow55 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨55, by decide +kernel⟩

private theorem seedRow55_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow55 = true := by
  decide +kernel

private def seedRow56 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨56, by decide +kernel⟩

private theorem seedRow56_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow56 = true := by
  decide +kernel

private def seedRow57 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨57, by decide +kernel⟩

private theorem seedRow57_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow57 = true := by
  decide +kernel

private def seedRow58 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨58, by decide +kernel⟩

private theorem seedRow58_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow58 = true := by
  decide +kernel

private def seedRow59 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨59, by decide +kernel⟩

private theorem seedRow59_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow59 = true := by
  decide +kernel

private def seedRow60 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨60, by decide +kernel⟩

private theorem seedRow60_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow60 = true := by
  decide +kernel

theorem secondNear_suffix_slice_009 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 52).take 9).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow52_checked
  · exact seedRow53_checked
  · exact seedRow54_checked
  · exact seedRow55_checked
  · exact seedRow56_checked
  · exact seedRow57_checked
  · exact seedRow58_checked
  · exact seedRow59_checked
  · exact seedRow60_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
