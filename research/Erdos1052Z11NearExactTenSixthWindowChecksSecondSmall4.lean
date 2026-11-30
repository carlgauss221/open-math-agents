import Erdos1052Z11NearExactTenSixthWindowCheckBlocks

namespace OMA.Erdos1052Z11NearExactTenSixthWindowChecks

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem second_small_block_12 : blockCheck 57541523968855453 25364273089539473407 12 = true := by
  decide +kernel

theorem second_small_block_13 : blockCheck 57541523968855453 25364273089539473407 13 = true := by
  decide +kernel

theorem second_small_block_14 : blockCheck 57541523968855453 25364273089539473407 14 = true := by
  decide +kernel

theorem second_small_block_15 : blockCheck 57541523968855453 25364273089539473407 15 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenSixthWindowChecks
