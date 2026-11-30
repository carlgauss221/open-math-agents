import Erdos1052Z11NearExactTwelveEighthCriticalFirstNearCheck0011
import Erdos1052Z11NearExactTwelveEighthCriticalFirstNearHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem firstNearHeadBlock22S1 :
    (((criticalFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 9803234355530954362111 (nearPrefixProducts 57541523965341613 25364273089539473407 [117845041088275939327,1197513616878056488663,9803234355530954362111])).drop 1).take 1).all (fun s => criticalAtFourth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 9803234355530954362111 s (extendProducts (nearPrefixProducts 57541523965341613 25364273089539473407 [117845041088275939327,1197513616878056488663,9803234355530954362111]) s)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearExactTwelveEighthCritical
