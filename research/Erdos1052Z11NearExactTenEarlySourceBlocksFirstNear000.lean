import Erdos1052Z11NearExactTenEarlySourceChecks

namespace OMA.Erdos1052Z11NearExactTenEarlySourceGaps

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem early_block_FirstNear_000 :
    earlySourceBlockCheck firstNearSourceTree 57541523965341613 25364273089539473407 0 12 = true := by
  decide +kernel

theorem early_block_FirstNear_012 :
    earlySourceBlockCheck firstNearSourceTree 57541523965341613 25364273089539473407 12 12 = true := by
  decide +kernel

theorem early_block_FirstNear_024 :
    earlySourceBlockCheck firstNearSourceTree 57541523965341613 25364273089539473407 24 12 = true := by
  decide +kernel

theorem early_block_FirstNear_036 :
    earlySourceBlockCheck firstNearSourceTree 57541523965341613 25364273089539473407 36 12 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenEarlySourceGaps
