import Erdos1052Z11NearEightPrefixHeads

namespace OMA.Erdos1052Z11NearEightPrefixChecks

set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem rows_SecondNear_051 (i : Fin 8) :
    checkPair 57541523968855453 25364273089539473407 (pairAt 57541523968855453 25364273089539473407 (51 + i.val)) = true := by
  fin_cases i <;> decide +kernel

end OMA.Erdos1052Z11NearEightPrefixChecks
