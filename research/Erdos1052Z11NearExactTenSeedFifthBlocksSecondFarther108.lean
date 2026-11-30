import Erdos1052Z11NearExactTenSeedFifthChecks

namespace OMA.Erdos1052Z11NearExactTenSeedFifthCover

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem fifth_block_SecondFarther_108 : fifthBlockCheck 57541523968855453 40509232342592651263 108 12 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenSeedFifthCover
