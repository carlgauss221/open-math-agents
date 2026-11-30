import Erdos1052Z11NearExactTwelveSeventhCoreUpperGroups

namespace OMA.Erdos1052Z11NearExactTwelveSeventhCoreCandidates

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem FirstNearGroup3 : upperRowGroup 57541523965341613 25364273089539473407 18 8 = true := by
  decide +kernel

theorem FirstNearGroup4 : upperRowGroup 57541523965341613 25364273089539473407 26 10 = true := by
  decide +kernel

theorem FirstNearGroup5 : upperRowGroup 57541523965341613 25364273089539473407 36 13 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTwelveSeventhCoreCandidates
