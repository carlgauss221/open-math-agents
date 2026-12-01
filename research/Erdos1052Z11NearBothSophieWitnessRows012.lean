import Erdos1052Z11NearSophieWitnessRows012
import Erdos1052Z11NearPairedSophieRows

namespace OMA.Erdos1052Z11NearBothSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)
open OMA.Erdos1052Z11NearSophieWitnessTable (witnessRows012_checked)
open OMA.Erdos1052Z11NearPairedSophieRows (paired_sophie_rows_checked)

set_option maxRecDepth 23000
set_option maxHeartbeats 0
set_option exponentiation.threshold 65000

def bothSophieRows012 : List (ℕ × Bool × ℕ × ℕ) := [
  (26849, false, 193, 463), (26891, true, 7, 59), (26921, false, 241, 3150233),
  (26947, false, 67, 2593), (27011, true, 7, 19872623), (27059, true, 7, 37),
  (27067, false, 37, 73), (27211, false, 37, 73), (27281, false, 97, 87407),
  (27329, true, 23, 5246977), (27361, true, 223, 8641), (27409, true, 67, 577),
  (27449, true, 157, 241), (27529, true, 59, 433), (27673, true, 59, 433),
  (27689, true, 23, 241), (27803, true, 7, 1153), (27809, false, 193, 9227),
  (27947, false, 5, 7), (28019, true, 7, 71), (28201, true, 67, 433),
  (28211, true, 7, 37)
]

theorem bothSophieRows012_checked {s rFirst rOther : ℕ} {sign : Bool}
    (hMem : (s,sign,rFirst,rOther) ∈ bothSophieRows012) :
    ∃ rp rm : ℕ, sophieSuccessorRowCheck s true rp = true ∧ sophieSuccessorRowCheck s false rm = true :=
  paired_sophie_rows_checked witnessRows012_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearBothSophieWitnessTable
