import Erdos1052Z11NearExactTenEarlySourceChecks

namespace OMA.Erdos1052Z11NearExactTenEarlySourceGaps

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem early_block_SecondFarther_144 :
    earlySourceBlockCheck secondFartherSourceTree 57541523968855453 40509232342592651263 144 12 = true := by
  decide +kernel

theorem early_block_SecondFarther_156 :
    earlySourceBlockCheck secondFartherSourceTree 57541523968855453 40509232342592651263 156 12 = true := by
  decide +kernel

theorem early_block_SecondFarther_168 :
    earlySourceBlockCheck secondFartherSourceTree 57541523968855453 40509232342592651263 168 12 = true := by
  decide +kernel

theorem early_block_SecondFarther_180 :
    earlySourceBlockCheck secondFartherSourceTree 57541523968855453 40509232342592651263 180 12 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenEarlySourceGaps
