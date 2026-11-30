import Erdos1052Z11NearExactTwelveSeventhCoreUpperGroups

namespace OMA.Erdos1052Z11NearExactTwelveSeventhCoreCandidates

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem FirstNearGroup6 : upperRowGroup 57541523965341613 25364273089539473407 49 14 = true := by
  decide +kernel

theorem FirstNearGroup7 : upperRowGroup 57541523965341613 25364273089539473407 63 26 = true := by
  decide +kernel

theorem FirstNearGroup8 : upperRowGroup 57541523965341613 25364273089539473407 89 16 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTwelveSeventhCoreCandidates
