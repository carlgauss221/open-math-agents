import Erdos1052Z11NearExactTenSixthWindowCheckBlocks

namespace OMA.Erdos1052Z11NearExactTenSixthWindowChecks

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem second_large_block_0 : blockCheck 57541523968855453 40509232342592651263 0 = true := by
  decide +kernel

theorem second_large_block_1 : blockCheck 57541523968855453 40509232342592651263 1 = true := by
  decide +kernel

theorem second_large_block_2 : blockCheck 57541523968855453 40509232342592651263 2 = true := by
  decide +kernel

theorem second_large_block_3 : blockCheck 57541523968855453 40509232342592651263 3 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenSixthWindowChecks
