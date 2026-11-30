import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0001SplitBSplitA
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0001SplitA
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem secondFartherHeadBlock6OK :
    secondFartherHeadBlock6.all (criticalHeadCheck 57541523968855453 40509232342592651263) = true := by
  decide +kernel

theorem secondFartherHeadBlock7OK :
    secondFartherHeadBlock7.all (criticalHeadCheck 57541523968855453 40509232342592651263) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearExactTwelveEighthCritical
