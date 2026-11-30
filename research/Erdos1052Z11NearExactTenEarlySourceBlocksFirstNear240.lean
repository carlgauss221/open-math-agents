import Erdos1052Z11NearExactTenEarlySourceChecks

namespace OMA.Erdos1052Z11NearExactTenEarlySourceGaps

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem early_block_FirstNear_240 :
    earlySourceBlockCheck firstNearSourceTree 57541523965341613 25364273089539473407 240 12 = true := by
  decide +kernel

theorem early_block_FirstNear_252 :
    earlySourceBlockCheck firstNearSourceTree 57541523965341613 25364273089539473407 252 12 = true := by
  decide +kernel

theorem early_block_FirstNear_264 :
    earlySourceBlockCheck firstNearSourceTree 57541523965341613 25364273089539473407 264 12 = true := by
  decide +kernel

theorem early_block_FirstNear_276 :
    earlySourceBlockCheck firstNearSourceTree 57541523965341613 25364273089539473407 276 12 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenEarlySourceGaps
