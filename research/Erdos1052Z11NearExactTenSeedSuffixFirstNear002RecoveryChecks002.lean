import Erdos1052Z11NearExactTenSeedSuffixFirstNear002RecoveryData

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

theorem firstNearRecovery002SeedRow8_part6 :
    (((seedFourthList 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8).drop 8).take 1).all (seedFourthTest 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8) = true := by
  decide +kernel

theorem firstNearRecovery002SeedRow8_part7 :
    (((seedFourthList 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8).drop 9).take 1).all (seedFourthTest 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8) = true := by
  decide +kernel

theorem firstNearRecovery002SeedRow8_part8 :
    (((seedFourthList 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8).drop 10).take 1).all (seedFourthTest 57541523965341613 25364273089539473407 firstNearRecovery002SeedRow8) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenSeedTraversal
