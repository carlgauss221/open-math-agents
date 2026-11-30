import Erdos1052Z11NearExactTenEarlySourceChecks

namespace OMA.Erdos1052Z11NearExactTenEarlySourceGaps

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem early_block_FirstFarther_288 :
    earlySourceBlockCheck firstFartherSourceTree 57541523965341613 40509232342592651263 288 12 = true := by
  decide +kernel

theorem early_block_FirstFarther_300 :
    earlySourceBlockCheck firstFartherSourceTree 57541523965341613 40509232342592651263 300 12 = true := by
  decide +kernel

theorem early_block_FirstFarther_312 :
    earlySourceBlockCheck firstFartherSourceTree 57541523965341613 40509232342592651263 312 12 = true := by
  decide +kernel

theorem early_block_FirstFarther_324 :
    earlySourceBlockCheck firstFartherSourceTree 57541523965341613 40509232342592651263 324 12 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenEarlySourceGaps
