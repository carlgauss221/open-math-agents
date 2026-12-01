import Erdos1052Z11NearBinaryLinkDeltaKernel
import Erdos1052Z11NearElevenLink1138FirstPart045

namespace OMA.Erdos1052Z11NearBinaryLinkDelta

open OMA.Erdos1052Z11NearElevenLink1138 (firstElevenPart045)

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 6000

theorem binary_link_delta_first045_checked :
    binaryLinkDeltaPartsCheck 57541523965341613 firstElevenPart045 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearBinaryLinkDelta
