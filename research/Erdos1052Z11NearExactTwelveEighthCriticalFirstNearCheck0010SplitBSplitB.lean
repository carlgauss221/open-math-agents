import Erdos1052Z11NearExactTwelveEighthCriticalFirstNearCheck0010SplitBSplitA
import Erdos1052Z11NearExactTwelveEighthCriticalFirstNearCheck0010SplitA
import Erdos1052Z11NearExactTwelveEighthCriticalFirstNearCheck0009
import Erdos1052Z11NearExactTwelveEighthCriticalFirstNearHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem firstNearHeadBlock17OK :
    firstNearHeadBlock17.all (criticalHeadCheck 57541523965341613 25364273089539473407) = true := by
  simp only [firstNearHeadBlock17, List.all_cons, List.all_nil, firstNearHeadBlock17Complete, Bool.and_self]

theorem firstNearHeadBlock18OK :
    firstNearHeadBlock18.all (criticalHeadCheck 57541523965341613 25364273089539473407) = true := by
  decide +kernel

theorem firstNearHeadBlock19OK :
    firstNearHeadBlock19.all (criticalHeadCheck 57541523965341613 25364273089539473407) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearExactTwelveEighthCritical
