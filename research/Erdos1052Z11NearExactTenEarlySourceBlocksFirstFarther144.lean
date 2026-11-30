import Erdos1052Z11NearExactTenEarlySourceChecks

namespace OMA.Erdos1052Z11NearExactTenEarlySourceGaps

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem early_block_FirstFarther_144 :
    earlySourceBlockCheck firstFartherSourceTree 57541523965341613 40509232342592651263 144 12 = true := by
  decide +kernel

theorem early_block_FirstFarther_156 :
    earlySourceBlockCheck firstFartherSourceTree 57541523965341613 40509232342592651263 156 12 = true := by
  decide +kernel

theorem early_block_FirstFarther_168 :
    earlySourceBlockCheck firstFartherSourceTree 57541523965341613 40509232342592651263 168 12 = true := by
  decide +kernel

theorem early_block_FirstFarther_180 :
    earlySourceBlockCheck firstFartherSourceTree 57541523965341613 40509232342592651263 180 12 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenEarlySourceGaps
