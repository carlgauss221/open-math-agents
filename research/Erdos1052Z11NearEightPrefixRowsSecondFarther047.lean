import Erdos1052Z11NearEightPrefixHeads

namespace OMA.Erdos1052Z11NearEightPrefixChecks

set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem rows_SecondFarther_047 (i : Fin 10) :
    checkPair 57541523968855453 40509232342592651263 (pairAt 57541523968855453 40509232342592651263 (47 + i.val)) = true := by
  fin_cases i <;> decide +kernel

end OMA.Erdos1052Z11NearEightPrefixChecks
