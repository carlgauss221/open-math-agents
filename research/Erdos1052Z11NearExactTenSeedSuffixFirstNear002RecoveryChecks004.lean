import Erdos1052Z11NearExactTenSeedSuffixFirstNear002RecoveryData

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

theorem firstNearRecovery002SeedRow8_part12 :
    (((seedFourthList 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8).drop 20).take 3).all (seedFourthTest 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenSeedTraversal
