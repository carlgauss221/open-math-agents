import Erdos1052Z11NearExactTenEarlySourceChecks

namespace OMA.Erdos1052Z11NearExactTenEarlySourceGaps

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem early_block_FirstNear_144 :
    earlySourceBlockCheck firstNearSourceTree 57541523965341613 25364273089539473407 144 12 = true := by
  decide +kernel

theorem early_block_FirstNear_156 :
    earlySourceBlockCheck firstNearSourceTree 57541523965341613 25364273089539473407 156 12 = true := by
  decide +kernel

theorem early_block_FirstNear_168 :
    earlySourceBlockCheck firstNearSourceTree 57541523965341613 25364273089539473407 168 12 = true := by
  decide +kernel

theorem early_block_FirstNear_180 :
    earlySourceBlockCheck firstNearSourceTree 57541523965341613 25364273089539473407 180 12 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenEarlySourceGaps
