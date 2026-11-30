import Erdos1052Z11NearExactTenSixthWindowCheckBlocks

namespace OMA.Erdos1052Z11NearExactTenSixthWindowChecks

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem second_small_block_8 : blockCheck 57541523968855453 25364273089539473407 8 = true := by
  decide +kernel

theorem second_small_block_9 : blockCheck 57541523968855453 25364273089539473407 9 = true := by
  decide +kernel

theorem second_small_block_10 : blockCheck 57541523968855453 25364273089539473407 10 = true := by
  decide +kernel

theorem second_small_block_11 : blockCheck 57541523968855453 25364273089539473407 11 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenSixthWindowChecks
