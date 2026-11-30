import Erdos1052Z11NearExactTenEarlySourceChecks

namespace OMA.Erdos1052Z11NearExactTenEarlySourceGaps

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem early_block_SecondNear_144 :
    earlySourceBlockCheck secondNearSourceTree 57541523968855453 25364273089539473407 144 12 = true := by
  decide +kernel

theorem early_block_SecondNear_156 :
    earlySourceBlockCheck secondNearSourceTree 57541523968855453 25364273089539473407 156 12 = true := by
  decide +kernel

theorem early_block_SecondNear_168 :
    earlySourceBlockCheck secondNearSourceTree 57541523968855453 25364273089539473407 168 12 = true := by
  decide +kernel

theorem early_block_SecondNear_180 :
    earlySourceBlockCheck secondNearSourceTree 57541523968855453 25364273089539473407 180 12 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenEarlySourceGaps
