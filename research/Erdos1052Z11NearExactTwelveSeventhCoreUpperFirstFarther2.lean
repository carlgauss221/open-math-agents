import Erdos1052Z11NearExactTwelveSeventhCoreUpperGroups

namespace OMA.Erdos1052Z11NearExactTwelveSeventhCoreCandidates

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem FirstFartherGroup6 : upperRowGroup 57541523965341613 40509232342592651263 50 15 = true := by
  decide +kernel

theorem FirstFartherGroup7 : upperRowGroup 57541523965341613 40509232342592651263 65 27 = true := by
  decide +kernel

theorem FirstFartherGroup8 : upperRowGroup 57541523965341613 40509232342592651263 92 14 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTwelveSeventhCoreCandidates
