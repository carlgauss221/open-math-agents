import Erdos1052Z11NearExactTwelveSeventhCoreUpperGroups

namespace OMA.Erdos1052Z11NearExactTwelveSeventhCoreCandidates

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem FirstFartherGroup3 : upperRowGroup 57541523965341613 40509232342592651263 18 9 = true := by
  decide +kernel

theorem FirstFartherGroup4 : upperRowGroup 57541523965341613 40509232342592651263 27 10 = true := by
  decide +kernel

theorem FirstFartherGroup5 : upperRowGroup 57541523965341613 40509232342592651263 37 13 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTwelveSeventhCoreCandidates
