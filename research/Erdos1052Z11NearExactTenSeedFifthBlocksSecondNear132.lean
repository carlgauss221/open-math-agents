import Erdos1052Z11NearExactTenSeedFifthChecks

namespace OMA.Erdos1052Z11NearExactTenSeedFifthCover

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem fifth_block_SecondNear_132 : fifthBlockCheck 57541523968855453 25364273089539473407 132 12 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenSeedFifthCover
