import Erdos1052Z11NearExactTenSixthWindowCheckBlocks

namespace OMA.Erdos1052Z11NearExactTenSixthWindowChecks

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem first_small_block_24 : blockCheck 57541523965341613 25364273089539473407 24 = true := by
  decide +kernel

theorem first_small_block_25 : blockCheck 57541523965341613 25364273089539473407 25 = true := by
  decide +kernel

theorem first_small_block_26 : blockCheck 57541523965341613 25364273089539473407 26 = true := by
  decide +kernel

theorem first_small_block_27 : blockCheck 57541523965341613 25364273089539473407 27 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenSixthWindowChecks
