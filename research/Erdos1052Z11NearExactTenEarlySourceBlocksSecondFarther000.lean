import Erdos1052Z11NearExactTenEarlySourceChecks

namespace OMA.Erdos1052Z11NearExactTenEarlySourceGaps

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem early_block_SecondFarther_000 :
    earlySourceBlockCheck secondFartherSourceTree 57541523968855453 40509232342592651263 0 12 = true := by
  decide +kernel

theorem early_block_SecondFarther_012 :
    earlySourceBlockCheck secondFartherSourceTree 57541523968855453 40509232342592651263 12 12 = true := by
  decide +kernel

theorem early_block_SecondFarther_024 :
    earlySourceBlockCheck secondFartherSourceTree 57541523968855453 40509232342592651263 24 12 = true := by
  decide +kernel

theorem early_block_SecondFarther_036 :
    earlySourceBlockCheck secondFartherSourceTree 57541523968855453 40509232342592651263 36 12 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenEarlySourceGaps
