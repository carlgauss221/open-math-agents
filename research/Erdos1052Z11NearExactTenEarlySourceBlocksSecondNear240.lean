import Erdos1052Z11NearExactTenEarlySourceChecks

namespace OMA.Erdos1052Z11NearExactTenEarlySourceGaps

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem early_block_SecondNear_240 :
    earlySourceBlockCheck secondNearSourceTree 57541523968855453 25364273089539473407 240 12 = true := by
  decide +kernel

theorem early_block_SecondNear_252 :
    earlySourceBlockCheck secondNearSourceTree 57541523968855453 25364273089539473407 252 12 = true := by
  decide +kernel

theorem early_block_SecondNear_264 :
    earlySourceBlockCheck secondNearSourceTree 57541523968855453 25364273089539473407 264 12 = true := by
  decide +kernel

theorem early_block_SecondNear_276 :
    earlySourceBlockCheck secondNearSourceTree 57541523968855453 25364273089539473407 276 12 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenEarlySourceGaps
