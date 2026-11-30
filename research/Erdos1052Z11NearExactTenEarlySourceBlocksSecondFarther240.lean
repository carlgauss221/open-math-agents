import Erdos1052Z11NearExactTenEarlySourceChecks

namespace OMA.Erdos1052Z11NearExactTenEarlySourceGaps

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem early_block_SecondFarther_240 :
    earlySourceBlockCheck secondFartherSourceTree 57541523968855453 40509232342592651263 240 12 = true := by
  decide +kernel

theorem early_block_SecondFarther_252 :
    earlySourceBlockCheck secondFartherSourceTree 57541523968855453 40509232342592651263 252 12 = true := by
  decide +kernel

theorem early_block_SecondFarther_264 :
    earlySourceBlockCheck secondFartherSourceTree 57541523968855453 40509232342592651263 264 12 = true := by
  decide +kernel

theorem early_block_SecondFarther_276 :
    earlySourceBlockCheck secondFartherSourceTree 57541523968855453 40509232342592651263 276 12 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenEarlySourceGaps
