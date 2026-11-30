import Erdos1052Z11NearExactTenSixthWindowCheckBlocks

namespace OMA.Erdos1052Z11NearExactTenSixthWindowChecks

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem first_large_block_12 : blockCheck 57541523965341613 40509232342592651263 12 = true := by
  decide +kernel

theorem first_large_block_13 : blockCheck 57541523965341613 40509232342592651263 13 = true := by
  decide +kernel

theorem first_large_block_14 : blockCheck 57541523965341613 40509232342592651263 14 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenSixthWindowChecks
