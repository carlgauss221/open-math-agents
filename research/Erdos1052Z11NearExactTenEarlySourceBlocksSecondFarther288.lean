import Erdos1052Z11NearExactTenEarlySourceChecks

namespace OMA.Erdos1052Z11NearExactTenEarlySourceGaps

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem early_block_SecondFarther_288 :
    earlySourceBlockCheck secondFartherSourceTree 57541523968855453 40509232342592651263 288 12 = true := by
  decide +kernel

theorem early_block_SecondFarther_300 :
    earlySourceBlockCheck secondFartherSourceTree 57541523968855453 40509232342592651263 300 12 = true := by
  decide +kernel

theorem early_block_SecondFarther_312 :
    earlySourceBlockCheck secondFartherSourceTree 57541523968855453 40509232342592651263 312 12 = true := by
  decide +kernel

theorem early_block_SecondFarther_324 :
    earlySourceBlockCheck secondFartherSourceTree 57541523968855453 40509232342592651263 324 9 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenEarlySourceGaps
