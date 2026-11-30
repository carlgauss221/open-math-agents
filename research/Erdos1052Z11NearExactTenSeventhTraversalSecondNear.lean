import Erdos1052Z11NearExactTenSeventhTraversalSupport

namespace OMA.Erdos1052Z11NearExactTenSeventhThresholds

set_option maxRecDepth 29000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem seventh_second_near_row (i : Fin (pairTraversalRows 57541523968855453 25364273089539473407).length) :
    pairRowChecked 57541523968855453 25364273089539473407 ((pairTraversalRows 57541523968855453 25364273089539473407).get i) := by
  fin_cases i <;> decide +kernel

end OMA.Erdos1052Z11NearExactTenSeventhThresholds
