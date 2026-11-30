import Erdos1052Z11NearExactTenEarlySourceChecks

namespace OMA.Erdos1052Z11NearExactTenEarlySourceGaps

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem early_block_FirstFarther_096 :
    earlySourceBlockCheck firstFartherSourceTree 57541523965341613 40509232342592651263 96 12 = true := by
  decide +kernel

theorem early_block_FirstFarther_108 :
    earlySourceBlockCheck firstFartherSourceTree 57541523965341613 40509232342592651263 108 12 = true := by
  decide +kernel

theorem early_block_FirstFarther_120 :
    earlySourceBlockCheck firstFartherSourceTree 57541523965341613 40509232342592651263 120 12 = true := by
  decide +kernel

theorem early_block_FirstFarther_132 :
    earlySourceBlockCheck firstFartherSourceTree 57541523965341613 40509232342592651263 132 12 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenEarlySourceGaps
