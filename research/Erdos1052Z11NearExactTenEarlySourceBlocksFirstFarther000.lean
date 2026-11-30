import Erdos1052Z11NearExactTenEarlySourceChecks

namespace OMA.Erdos1052Z11NearExactTenEarlySourceGaps

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem early_block_FirstFarther_000 :
    earlySourceBlockCheck firstFartherSourceTree 57541523965341613 40509232342592651263 0 12 = true := by
  decide +kernel

theorem early_block_FirstFarther_012 :
    earlySourceBlockCheck firstFartherSourceTree 57541523965341613 40509232342592651263 12 12 = true := by
  decide +kernel

theorem early_block_FirstFarther_024 :
    earlySourceBlockCheck firstFartherSourceTree 57541523965341613 40509232342592651263 24 12 = true := by
  decide +kernel

theorem early_block_FirstFarther_036 :
    earlySourceBlockCheck firstFartherSourceTree 57541523965341613 40509232342592651263 36 12 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenEarlySourceGaps
