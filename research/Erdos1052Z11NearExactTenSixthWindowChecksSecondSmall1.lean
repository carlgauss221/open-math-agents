import Erdos1052Z11NearExactTenSixthWindowCheckBlocks

namespace OMA.Erdos1052Z11NearExactTenSixthWindowChecks

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem second_small_block_0 : blockCheck 57541523968855453 25364273089539473407 0 = true := by
  decide +kernel

theorem second_small_block_1 : blockCheck 57541523968855453 25364273089539473407 1 = true := by
  decide +kernel

theorem second_small_block_2 : blockCheck 57541523968855453 25364273089539473407 2 = true := by
  decide +kernel

theorem second_small_block_3 : blockCheck 57541523968855453 25364273089539473407 3 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenSixthWindowChecks
