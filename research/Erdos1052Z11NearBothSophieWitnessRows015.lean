import Erdos1052Z11NearSophieWitnessRows015
import Erdos1052Z11NearPairedSophieRows

namespace OMA.Erdos1052Z11NearBothSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)
open OMA.Erdos1052Z11NearSophieWitnessTable (witnessRows015_checked)
open OMA.Erdos1052Z11NearPairedSophieRows (paired_sophie_rows_checked)

set_option maxRecDepth 23000
set_option maxHeartbeats 0
set_option exponentiation.threshold 65000

def bothSophieRows015 : List (ℕ × Bool × ℕ × ℕ) := [
  (30707, false, 5, 7), (30713, false, 241, 10343), (30763, false, 317, 262657),
  (30803, true, 7, 37), (30809, false, 241, 12401), (30841, true, 67, 433),
  (30881, true, 157, 193), (30931, true, 73, 82031), (30971, true, 7, 463),
  (30977, true, 59239, 9850369), (31091, true, 7, 37), (31121, true, 23, 97),
  (31153, true, 59, 577), (31193, true, 103, 241), (31249, true, 2467, 66529),
  (31259, true, 7, 1153), (31267, false, 5, 487), (31307, true, 7, 37),
  (31379, true, 7, 37)
]

theorem bothSophieRows015_checked {s rFirst rOther : ℕ} {sign : Bool}
    (hMem : (s,sign,rFirst,rOther) ∈ bothSophieRows015) :
    ∃ rp rm : ℕ, sophieSuccessorRowCheck s true rp = true ∧ sophieSuccessorRowCheck s false rm = true :=
  paired_sophie_rows_checked witnessRows015_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearBothSophieWitnessTable
