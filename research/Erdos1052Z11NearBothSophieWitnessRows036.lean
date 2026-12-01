import Erdos1052Z11NearSophieWitnessRows036
import Erdos1052Z11NearPairedSophieRows

namespace OMA.Erdos1052Z11NearBothSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)
open OMA.Erdos1052Z11NearSophieWitnessTable (witnessRows036_checked)
open OMA.Erdos1052Z11NearPairedSophieRows (paired_sophie_rows_checked)

set_option maxRecDepth 23000
set_option maxHeartbeats 0
set_option exponentiation.threshold 65000

def bothSophieRows036 : List (ℕ × Bool × ℕ × ℕ) := [
  (53633, true, 103, 769), (53731, true, 2593, 5458469), (53897, false, 241, 2753),
  (54091, true, 271, 20868457), (54251, true, 7, 47), (54371, true, 7, 881),
  (54401, false, 769, 2161), (54403, false, 67, 73), (54409, true, 5, 433),
  (54419, true, 7, 37), (54563, true, 7, 37)
]

theorem bothSophieRows036_checked {s rFirst rOther : ℕ} {sign : Bool}
    (hMem : (s,sign,rFirst,rOther) ∈ bothSophieRows036) :
    ∃ rp rm : ℕ, sophieSuccessorRowCheck s true rp = true ∧ sophieSuccessorRowCheck s false rm = true :=
  paired_sophie_rows_checked witnessRows036_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearBothSophieWitnessTable
