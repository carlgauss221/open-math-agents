import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem secondFartherHeadsP0Eq :
    (criticalSecondChoices 57541523968855453 40509232342592651263 62331255119565671263).flatMap (fun q => (criticalThirdChoices 57541523968855453 40509232342592651263 62331255119565671263 q).map fun r => (62331255119565671263,q,r)) = secondFartherHeadsP0 := by
  decide +kernel


end OMA.Erdos1052Z11NearExactTwelveEighthCritical
