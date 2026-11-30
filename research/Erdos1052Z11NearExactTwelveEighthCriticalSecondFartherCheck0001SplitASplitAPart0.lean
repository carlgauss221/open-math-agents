import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0001SplitASplitAPart0Part0
import Erdos1052Z11NearExactTwelveEighthCriticalCheckJoin
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem secondFartherHeadBlock4OKChildren :
    ((secondFartherHeadBlock4.drop 0).take 1).all (criticalHeadCheck 57541523968855453 40509232342592651263) = true := by
  exact verified_singleton_slice (xs := secondFartherHeadBlock4) (test := (criticalHeadCheck 57541523968855453 40509232342592651263)) (i := 0) (show (secondFartherHeadBlock4.drop 0).take 1 = [(62331255119565671263,177917354031751407391,891203123142730227457)] by decide +kernel) secondFartherHeadBlock4OKChildrenChild

end OMA.Erdos1052Z11NearExactTwelveEighthCritical
