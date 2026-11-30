import Erdos1052Z11NearExactTenSixthWindowCheckBlocks

namespace OMA.Erdos1052Z11NearExactTenSixthWindowChecks

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem second_large_block_8 : blockCheck 57541523968855453 40509232342592651263 8 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenSixthWindowChecks
