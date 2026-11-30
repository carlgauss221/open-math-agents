import Erdos1052Z11NearExactTenSixthWindowCheckBlocks

namespace OMA.Erdos1052Z11NearExactTenSixthWindowChecks

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem first_small_block_20 : blockCheck 57541523965341613 25364273089539473407 20 = true := by
  decide +kernel

theorem first_small_block_21 : blockCheck 57541523965341613 25364273089539473407 21 = true := by
  decide +kernel

theorem first_small_block_22 : blockCheck 57541523965341613 25364273089539473407 22 = true := by
  decide +kernel

theorem first_small_block_23 : blockCheck 57541523965341613 25364273089539473407 23 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenSixthWindowChecks
