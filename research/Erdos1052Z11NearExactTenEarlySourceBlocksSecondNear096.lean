import Erdos1052Z11NearExactTenEarlySourceChecks

namespace OMA.Erdos1052Z11NearExactTenEarlySourceGaps

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem early_block_SecondNear_096 :
    earlySourceBlockCheck secondNearSourceTree 57541523968855453 25364273089539473407 96 12 = true := by
  decide +kernel

theorem early_block_SecondNear_108 :
    earlySourceBlockCheck secondNearSourceTree 57541523968855453 25364273089539473407 108 12 = true := by
  decide +kernel

theorem early_block_SecondNear_120 :
    earlySourceBlockCheck secondNearSourceTree 57541523968855453 25364273089539473407 120 12 = true := by
  decide +kernel

theorem early_block_SecondNear_132 :
    earlySourceBlockCheck secondNearSourceTree 57541523968855453 25364273089539473407 132 12 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenEarlySourceGaps
