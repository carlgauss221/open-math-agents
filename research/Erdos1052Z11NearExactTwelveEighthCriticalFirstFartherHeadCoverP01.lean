import Erdos1052Z11NearExactTwelveEighthCriticalFirstFartherHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem firstFartherHeadsP1Eq :
    (criticalSecondChoices 57541523965341613 40509232342592651263 70243201813508792023).flatMap (fun q => (criticalThirdChoices 57541523965341613 40509232342592651263 70243201813508792023 q).map fun r => (70243201813508792023,q,r)) = firstFartherHeadsP1 := by
  decide +kernel


end OMA.Erdos1052Z11NearExactTwelveEighthCritical
