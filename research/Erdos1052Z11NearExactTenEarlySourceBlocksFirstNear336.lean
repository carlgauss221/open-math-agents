import Erdos1052Z11NearExactTenEarlySourceChecks

namespace OMA.Erdos1052Z11NearExactTenEarlySourceGaps

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem early_block_FirstNear_336 :
    earlySourceBlockCheck firstNearSourceTree 57541523965341613 25364273089539473407 336 12 = true := by
  decide +kernel

theorem early_block_FirstNear_348 :
    earlySourceBlockCheck firstNearSourceTree 57541523965341613 25364273089539473407 348 5 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenEarlySourceGaps
