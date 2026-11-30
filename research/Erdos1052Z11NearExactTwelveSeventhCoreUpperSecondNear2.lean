import Erdos1052Z11NearExactTwelveSeventhCoreUpperGroups

namespace OMA.Erdos1052Z11NearExactTwelveSeventhCoreCandidates

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem SecondNearGroup6 : upperRowGroup 57541523968855453 25364273089539473407 50 15 = true := by
  decide +kernel

theorem SecondNearGroup7 : upperRowGroup 57541523968855453 25364273089539473407 65 28 = true := by
  decide +kernel

theorem SecondNearGroup8 : upperRowGroup 57541523968855453 25364273089539473407 93 22 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTwelveSeventhCoreCandidates
