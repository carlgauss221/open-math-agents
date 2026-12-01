import Erdos1052Z11NearMiddleElevenLinkData
import Erdos1052Z11NearElevenLink1138FirstPart082

namespace OMA.Erdos1052Z11NearMiddleElevenLinkChecks

set_option maxRecDepth 18000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 5000

theorem first_middle_part_082_checked :
    OMA.Erdos1052Z11NearElevenLink1138.firstElevenPart082.check (middleCheck 57541523965341613) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearMiddleElevenLinkChecks
