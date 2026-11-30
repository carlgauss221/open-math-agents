import Erdos1052Z11NearExactTenEarlySourceChecks

namespace OMA.Erdos1052Z11NearExactTenEarlySourceGaps

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem early_block_FirstFarther_192 :
    earlySourceBlockCheck firstFartherSourceTree 57541523965341613 40509232342592651263 192 12 = true := by
  decide +kernel

theorem early_block_FirstFarther_204 :
    earlySourceBlockCheck firstFartherSourceTree 57541523965341613 40509232342592651263 204 12 = true := by
  decide +kernel

theorem early_block_FirstFarther_216 :
    earlySourceBlockCheck firstFartherSourceTree 57541523965341613 40509232342592651263 216 12 = true := by
  decide +kernel

theorem early_block_FirstFarther_228 :
    earlySourceBlockCheck firstFartherSourceTree 57541523965341613 40509232342592651263 228 12 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenEarlySourceGaps
