import Erdos1052Z11NearExactTenSixthWindowCheckBlocks

namespace OMA.Erdos1052Z11NearExactTenSixthWindowChecks

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem first_small_block_16 : blockCheck 57541523965341613 25364273089539473407 16 = true := by
  decide +kernel

theorem first_small_block_17 : blockCheck 57541523965341613 25364273089539473407 17 = true := by
  decide +kernel

theorem first_small_block_18 : blockCheck 57541523965341613 25364273089539473407 18 = true := by
  decide +kernel

theorem first_small_block_19 : blockCheck 57541523965341613 25364273089539473407 19 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenSixthWindowChecks
