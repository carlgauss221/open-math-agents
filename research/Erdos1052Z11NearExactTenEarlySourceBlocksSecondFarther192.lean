import Erdos1052Z11NearExactTenEarlySourceChecks

namespace OMA.Erdos1052Z11NearExactTenEarlySourceGaps

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem early_block_SecondFarther_192 :
    earlySourceBlockCheck secondFartherSourceTree 57541523968855453 40509232342592651263 192 12 = true := by
  decide +kernel

theorem early_block_SecondFarther_204 :
    earlySourceBlockCheck secondFartherSourceTree 57541523968855453 40509232342592651263 204 12 = true := by
  decide +kernel

theorem early_block_SecondFarther_216 :
    earlySourceBlockCheck secondFartherSourceTree 57541523968855453 40509232342592651263 216 12 = true := by
  decide +kernel

theorem early_block_SecondFarther_228 :
    earlySourceBlockCheck secondFartherSourceTree 57541523968855453 40509232342592651263 228 12 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenEarlySourceGaps
