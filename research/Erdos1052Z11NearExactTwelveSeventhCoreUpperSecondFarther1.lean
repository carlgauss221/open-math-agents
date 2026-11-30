import Erdos1052Z11NearExactTwelveSeventhCoreUpperGroups

namespace OMA.Erdos1052Z11NearExactTwelveSeventhCoreCandidates

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem SecondFartherGroup3 : upperRowGroup 57541523968855453 40509232342592651263 18 10 = true := by
  decide +kernel

theorem SecondFartherGroup4 : upperRowGroup 57541523968855453 40509232342592651263 28 9 = true := by
  decide +kernel

theorem SecondFartherGroup5 : upperRowGroup 57541523968855453 40509232342592651263 37 13 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTwelveSeventhCoreCandidates
