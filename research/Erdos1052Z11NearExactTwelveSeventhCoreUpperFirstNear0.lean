import Erdos1052Z11NearExactTwelveSeventhCoreUpperGroups

namespace OMA.Erdos1052Z11NearExactTwelveSeventhCoreCandidates

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem FirstNearGroup0 : upperRowGroup 57541523965341613 25364273089539473407 0 5 = true := by
  decide +kernel

theorem FirstNearGroup1 : upperRowGroup 57541523965341613 25364273089539473407 5 5 = true := by
  decide +kernel

theorem FirstNearGroup2 : upperRowGroup 57541523965341613 25364273089539473407 10 8 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTwelveSeventhCoreCandidates
