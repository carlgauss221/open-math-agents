import Erdos1052Z11NearMiddleElevenLinkData
import Erdos1052Z11NearElevenLink1138SecondPart026

namespace OMA.Erdos1052Z11NearMiddleElevenLinkChecks

set_option maxRecDepth 18000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 5000

theorem second_middle_part_026_checked :
    OMA.Erdos1052Z11NearElevenLink1138.secondElevenPart026.check (middleCheck 57541523968855453) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearMiddleElevenLinkChecks
