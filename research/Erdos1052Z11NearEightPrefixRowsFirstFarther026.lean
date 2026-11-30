import Erdos1052Z11NearEightPrefixHeads

namespace OMA.Erdos1052Z11NearEightPrefixChecks

set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem rows_FirstFarther_026 (i : Fin 1) :
    checkPair 57541523965341613 40509232342592651263 (pairAt 57541523965341613 40509232342592651263 (26 + i.val)) = true := by
  have hi : i = 0 := Fin.ext (by omega)
  rw [hi]
  decide +kernel

end OMA.Erdos1052Z11NearEightPrefixChecks
