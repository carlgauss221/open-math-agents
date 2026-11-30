import Erdos1052Z11NearExactTenSixthWindowCheckBlocks

namespace OMA.Erdos1052Z11NearExactTenSixthWindowChecks

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem first_large_block_8 : blockCheck 57541523965341613 40509232342592651263 8 = true := by
  decide +kernel

theorem first_large_block_9 : blockCheck 57541523965341613 40509232342592651263 9 = true := by
  decide +kernel

theorem first_large_block_10 : blockCheck 57541523965341613 40509232342592651263 10 = true := by
  decide +kernel

theorem first_large_block_11 : blockCheck 57541523965341613 40509232342592651263 11 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenSixthWindowChecks
