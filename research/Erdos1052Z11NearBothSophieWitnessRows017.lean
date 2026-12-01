import Erdos1052Z11NearSophieWitnessRows017
import Erdos1052Z11NearPairedSophieRows

namespace OMA.Erdos1052Z11NearBothSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)
open OMA.Erdos1052Z11NearSophieWitnessTable (witnessRows017_checked)
open OMA.Erdos1052Z11NearPairedSophieRows (paired_sophie_rows_checked)

set_option maxRecDepth 23000
set_option maxHeartbeats 0
set_option exponentiation.threshold 65000

def bothSophieRows017 : List (ℕ × Bool × ℕ × ℕ) := [
  (31513, false, 433, 8677), (31601, false, 97, 103), (31627, false, 5, 262657),
  (31643, true, 7, 163), (31667, true, 7, 37), (31699, false, 67, 2593),
  (31729, true, 23, 577), (31817, true, 23, 241), (31883, true, 7, 37),
  (32003, true, 7, 1907), (32057, false, 241, 661), (32089, true, 23, 433),
  (32099, true, 7, 37), (32233, true, 157, 433), (32251, false, 37, 73),
  (32363, true, 7, 10253), (32369, false, 97, 421), (32467, false, 37, 73),
  (32491, false, 67, 271), (32497, false, 577, 496343), (32561, false, 97, 94834631),
  (32603, true, 7, 37), (32609, true, 23, 193)
]

theorem bothSophieRows017_checked {s rFirst rOther : ℕ} {sign : Bool}
    (hMem : (s,sign,rFirst,rOther) ∈ bothSophieRows017) :
    ∃ rp rm : ℕ, sophieSuccessorRowCheck s true rp = true ∧ sophieSuccessorRowCheck s false rm = true :=
  paired_sophie_rows_checked witnessRows017_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearBothSophieWitnessTable
