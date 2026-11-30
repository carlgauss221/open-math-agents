import Erdos1052Z11NearExactTenSeedSuffixFirstNear002RecoveryData
import Erdos1052Z11NearExactTenSeedSuffixFirstNear002RecoveryChecks000
import Erdos1052Z11NearExactTenSeedSuffixFirstNear002RecoveryChecks001
import Erdos1052Z11NearExactTenSeedSuffixFirstNear002RecoveryChecks002
import Erdos1052Z11NearExactTenSeedSuffixFirstNear002RecoveryChecks003
import Erdos1052Z11NearExactTenSeedSuffixFirstNear002RecoveryChecks004
import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private theorem seedRow8_checked : fullHeadCheck 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8).drop 0).all (seedFourthTest 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8) = true
  refine all_of_verified_fourth_slice firstNearRecovery002SeedRow8_part0 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8).drop 2).all (seedFourthTest 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8) = true
  refine all_of_verified_fourth_slice firstNearRecovery002SeedRow8_part1 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8).drop 3).all (seedFourthTest 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8) = true
  refine all_of_verified_fourth_slice firstNearRecovery002SeedRow8_part2 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8).drop 5).all (seedFourthTest 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8) = true
  refine all_of_verified_fourth_slice firstNearRecovery002SeedRow8_part3 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8).drop 6).all (seedFourthTest 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8) = true
  refine all_of_verified_fourth_slice firstNearRecovery002SeedRow8_part4 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8).drop 7).all (seedFourthTest 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8) = true
  refine all_of_verified_fourth_slice firstNearRecovery002SeedRow8_part5 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8).drop 8).all (seedFourthTest 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8) = true
  refine all_of_verified_fourth_slice firstNearRecovery002SeedRow8_part6 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8).drop 9).all (seedFourthTest 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8) = true
  refine all_of_verified_fourth_slice firstNearRecovery002SeedRow8_part7 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8).drop 10).all (seedFourthTest 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8) = true
  refine all_of_verified_fourth_slice firstNearRecovery002SeedRow8_part8 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8).drop 11).all (seedFourthTest 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8) = true
  refine all_of_verified_fourth_slice firstNearRecovery002SeedRow8_part9 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8).drop 12).all (seedFourthTest 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8) = true
  refine all_of_verified_fourth_slice firstNearRecovery002SeedRow8_part10 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8).drop 15).all (seedFourthTest 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8) = true
  refine all_of_verified_fourth_slice firstNearRecovery002SeedRow8_part11 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8).drop 20).all (seedFourthTest 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8) = true
  refine all_of_verified_fourth_slice firstNearRecovery002SeedRow8_part12 ?_
  change ((seedFourthList 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8).drop 23).all (seedFourthTest 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8) = true
  decide +kernel

theorem firstNear_suffix_slice_002 :
    (((seedHeadRows 57541523965341613 25364273089539473407).drop 8).take 1).all (fullHeadCheck 57541523965341613 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow8_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
