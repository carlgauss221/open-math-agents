import Erdos1052Z11NearExactTwelveEighthCriticalFirstFartherHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem firstFartherHeadsP4Eq :
    (criticalSecondChoices 57541523965341613 40509232342592651263 111400390403704158943).flatMap (fun q => (criticalThirdChoices 57541523965341613 40509232342592651263 111400390403704158943 q).map fun r => (111400390403704158943,q,r)) = firstFartherHeadsP4 := by
  decide +kernel


end OMA.Erdos1052Z11NearExactTwelveEighthCritical
