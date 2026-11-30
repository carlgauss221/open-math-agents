import Erdos1052Z11NearExactTenEarlySourceChecks

namespace OMA.Erdos1052Z11NearExactTenEarlySourceGaps

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem early_block_SecondNear_192 :
    earlySourceBlockCheck secondNearSourceTree 57541523968855453 25364273089539473407 192 12 = true := by
  decide +kernel

theorem early_block_SecondNear_204 :
    earlySourceBlockCheck secondNearSourceTree 57541523968855453 25364273089539473407 204 12 = true := by
  decide +kernel

theorem early_block_SecondNear_216 :
    earlySourceBlockCheck secondNearSourceTree 57541523968855453 25364273089539473407 216 12 = true := by
  decide +kernel

theorem early_block_SecondNear_228 :
    earlySourceBlockCheck secondNearSourceTree 57541523968855453 25364273089539473407 228 12 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenEarlySourceGaps
