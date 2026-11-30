import Erdos1052Z11NearExactTenSeedSuffixFirstNear002RecoveryData

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

theorem firstNearRecovery002SeedRow8_part0 :
    (((seedFourthList 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8).drop 0).take 2).all (seedFourthTest 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8) = true := by
  decide +kernel

theorem firstNearRecovery002SeedRow8_part1 :
    (((seedFourthList 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8).drop 2).take 1).all (seedFourthTest 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8) = true := by
  decide +kernel

theorem firstNearRecovery002SeedRow8_part2 :
    (((seedFourthList 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8).drop 3).take 2).all (seedFourthTest 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenSeedTraversal
