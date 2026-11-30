import Erdos1052Z11NearExactTenEarlySourceChecks

namespace OMA.Erdos1052Z11NearExactTenEarlySourceGaps

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem early_block_FirstNear_288 :
    earlySourceBlockCheck firstNearSourceTree 57541523965341613 25364273089539473407 288 12 = true := by
  decide +kernel

theorem early_block_FirstNear_300 :
    earlySourceBlockCheck firstNearSourceTree 57541523965341613 25364273089539473407 300 12 = true := by
  decide +kernel

theorem early_block_FirstNear_312 :
    earlySourceBlockCheck firstNearSourceTree 57541523965341613 25364273089539473407 312 12 = true := by
  decide +kernel

theorem early_block_FirstNear_324 :
    earlySourceBlockCheck firstNearSourceTree 57541523965341613 25364273089539473407 324 12 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenEarlySourceGaps
