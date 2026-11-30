import Erdos1052Z11NearExactTenEarlySourceChecks

namespace OMA.Erdos1052Z11NearExactTenEarlySourceGaps

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem early_block_SecondFarther_048 :
    earlySourceBlockCheck secondFartherSourceTree 57541523968855453 40509232342592651263 48 12 = true := by
  decide +kernel

theorem early_block_SecondFarther_060 :
    earlySourceBlockCheck secondFartherSourceTree 57541523968855453 40509232342592651263 60 12 = true := by
  decide +kernel

theorem early_block_SecondFarther_072 :
    earlySourceBlockCheck secondFartherSourceTree 57541523968855453 40509232342592651263 72 12 = true := by
  decide +kernel

theorem early_block_SecondFarther_084 :
    earlySourceBlockCheck secondFartherSourceTree 57541523968855453 40509232342592651263 84 12 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenEarlySourceGaps
