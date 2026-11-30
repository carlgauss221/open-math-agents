import Erdos1052Z11NearExactTenEarlySourceChecks

namespace OMA.Erdos1052Z11NearExactTenEarlySourceGaps

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem early_block_FirstFarther_240 :
    earlySourceBlockCheck firstFartherSourceTree 57541523965341613 40509232342592651263 240 12 = true := by
  decide +kernel

theorem early_block_FirstFarther_252 :
    earlySourceBlockCheck firstFartherSourceTree 57541523965341613 40509232342592651263 252 12 = true := by
  decide +kernel

theorem early_block_FirstFarther_264 :
    earlySourceBlockCheck firstFartherSourceTree 57541523965341613 40509232342592651263 264 12 = true := by
  decide +kernel

theorem early_block_FirstFarther_276 :
    earlySourceBlockCheck firstFartherSourceTree 57541523965341613 40509232342592651263 276 12 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenEarlySourceGaps
