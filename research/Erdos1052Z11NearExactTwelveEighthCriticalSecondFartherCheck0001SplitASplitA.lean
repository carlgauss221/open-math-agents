import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0001SplitASplitAPart0
import Erdos1052Z11NearExactTwelveEighthCriticalCheckJoin
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem secondFartherHeadBlock4OK :
    secondFartherHeadBlock4.all (criticalHeadCheck 57541523968855453 40509232342592651263) = true := by
  change (secondFartherHeadBlock4.drop 0).all (criticalHeadCheck 57541523968855453 40509232342592651263) = true
  refine all_of_parent_slice secondFartherHeadBlock4OKChildren ?_
  change (secondFartherHeadBlock4.drop 1).all (criticalHeadCheck 57541523968855453 40509232342592651263) = true
  decide +kernel

end OMA.Erdos1052Z11NearExactTwelveEighthCritical
