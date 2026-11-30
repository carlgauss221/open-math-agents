import Erdos1052Z11NearExactTenSixthWindowCheckBlocks

namespace OMA.Erdos1052Z11NearExactTenSixthWindowChecks

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem second_large_block_4 : blockCheck 57541523968855453 40509232342592651263 4 = true := by
  decide +kernel

theorem second_large_block_5 : blockCheck 57541523968855453 40509232342592651263 5 = true := by
  decide +kernel

theorem second_large_block_6 : blockCheck 57541523968855453 40509232342592651263 6 = true := by
  decide +kernel

theorem second_large_block_7 : blockCheck 57541523968855453 40509232342592651263 7 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenSixthWindowChecks
