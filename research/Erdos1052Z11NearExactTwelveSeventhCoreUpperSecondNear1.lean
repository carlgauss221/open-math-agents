import Erdos1052Z11NearExactTwelveSeventhCoreUpperGroups

namespace OMA.Erdos1052Z11NearExactTwelveSeventhCoreCandidates

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem SecondNearGroup3 : upperRowGroup 57541523968855453 25364273089539473407 18 9 = true := by
  decide +kernel

theorem SecondNearGroup4 : upperRowGroup 57541523968855453 25364273089539473407 27 10 = true := by
  decide +kernel

theorem SecondNearGroup5 : upperRowGroup 57541523968855453 25364273089539473407 37 13 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTwelveSeventhCoreCandidates
