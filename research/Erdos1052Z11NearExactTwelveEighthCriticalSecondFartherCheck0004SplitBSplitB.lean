import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0004SplitBSplitA
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0004SplitA
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0003
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem secondFartherHeadBlock15OK :
    secondFartherHeadBlock15.all (criticalHeadCheck 57541523968855453 40509232342592651263) = true := by
  simp only [secondFartherHeadBlock15, List.all_cons, List.all_nil, secondFartherHeadBlock15Complete, Bool.and_self]

theorem secondFartherHeadBlock16OK :
    secondFartherHeadBlock16.all (criticalHeadCheck 57541523968855453 40509232342592651263) = true := by
  decide +kernel

theorem secondFartherHeadBlock17OK :
    secondFartherHeadBlock17.all (criticalHeadCheck 57541523968855453 40509232342592651263) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearExactTwelveEighthCritical
