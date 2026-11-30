import Erdos1052Z11NearExactTenEarlySourceChecks

namespace OMA.Erdos1052Z11NearExactTenEarlySourceGaps

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem early_block_SecondNear_048 :
    earlySourceBlockCheck secondNearSourceTree 57541523968855453 25364273089539473407 48 12 = true := by
  decide +kernel

theorem early_block_SecondNear_060 :
    earlySourceBlockCheck secondNearSourceTree 57541523968855453 25364273089539473407 60 12 = true := by
  decide +kernel

theorem early_block_SecondNear_072 :
    earlySourceBlockCheck secondNearSourceTree 57541523968855453 25364273089539473407 72 12 = true := by
  decide +kernel

theorem early_block_SecondNear_084 :
    earlySourceBlockCheck secondNearSourceTree 57541523968855453 25364273089539473407 84 12 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenEarlySourceGaps
