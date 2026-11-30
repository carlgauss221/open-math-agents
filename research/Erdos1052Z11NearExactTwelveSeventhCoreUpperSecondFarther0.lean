import Erdos1052Z11NearExactTwelveSeventhCoreUpperGroups

namespace OMA.Erdos1052Z11NearExactTwelveSeventhCoreCandidates

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem SecondFartherGroup0 : upperRowGroup 57541523968855453 40509232342592651263 0 5 = true := by
  decide +kernel

theorem SecondFartherGroup1 : upperRowGroup 57541523968855453 40509232342592651263 5 5 = true := by
  decide +kernel

theorem SecondFartherGroup2 : upperRowGroup 57541523968855453 40509232342592651263 10 8 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTwelveSeventhCoreCandidates
