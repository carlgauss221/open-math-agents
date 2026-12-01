import Erdos1052Z11NearSophieWitnessRows035
import Erdos1052Z11NearPairedSophieRows

namespace OMA.Erdos1052Z11NearBothSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)
open OMA.Erdos1052Z11NearSophieWitnessTable (witnessRows035_checked)
open OMA.Erdos1052Z11NearPairedSophieRows (paired_sophie_rows_checked)

set_option maxRecDepth 23000
set_option maxHeartbeats 0
set_option exponentiation.threshold 65000

def bothSophieRows035 : List (ℕ × Bool × ℕ × ℕ) := [
  (51691, false, 37, 73), (51713, true, 23, 310273), (51803, true, 7, 449),
  (51827, true, 7, 37), (51859, false, 47, 6967), (51929, true, 223, 241),
  (51977, true, 23, 241), (52027, false, 67, 73), (52057, true, 23, 1297),
  (52067, false, 5, 7), (52153, true, 23, 433), (52201, true, 157, 2161),
  (52291, false, 67, 271), (52321, true, 23, 1153), (52379, true, 7, 71),
  (52721, false, 97, 157), (52747, true, 73, 4937), (52769, true, 23, 193),
  (53147, true, 7, 47), (53419, false, 37, 73), (53609, false, 241, 2473)
]

theorem bothSophieRows035_checked {s rFirst rOther : ℕ} {sign : Bool}
    (hMem : (s,sign,rFirst,rOther) ∈ bothSophieRows035) :
    ∃ rp rm : ℕ, sophieSuccessorRowCheck s true rp = true ∧ sophieSuccessorRowCheck s false rm = true :=
  paired_sophie_rows_checked witnessRows035_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearBothSophieWitnessTable
