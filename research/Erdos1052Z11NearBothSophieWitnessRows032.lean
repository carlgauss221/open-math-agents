import Erdos1052Z11NearSophieWitnessRows032
import Erdos1052Z11NearPairedSophieRows

namespace OMA.Erdos1052Z11NearBothSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)
open OMA.Erdos1052Z11NearSophieWitnessTable (witnessRows032_checked)
open OMA.Erdos1052Z11NearPairedSophieRows (paired_sophie_rows_checked)

set_option maxRecDepth 23000
set_option maxHeartbeats 0
set_option exponentiation.threshold 65000

def bothSophieRows032 : List (ℕ × Bool × ℕ × ℕ) := [
  (47419, true, 73, 19661), (47441, false, 97, 6389), (47459, true, 7, 643),
  (47491, true, 73, 38461), (47609, true, 5, 241), (47659, false, 37, 73),
  (47713, true, 59, 1153), (47843, true, 7, 163), (47857, true, 59, 577),
  (47881, false, 2161, 933949), (47939, true, 7, 37), (48121, false, 433, 68927),
  (48163, false, 37, 73), (48193, true, 23, 3457), (48259, false, 245909, 262657),
  (48353, true, 157, 193), (48409, true, 59, 433), (48491, true, 7, 163),
  (48497, false, 97, 52937), (48731, true, 7, 37), (48859, false, 67, 73)
]

theorem bothSophieRows032_checked {s rFirst rOther : ℕ} {sign : Bool}
    (hMem : (s,sign,rFirst,rOther) ∈ bothSophieRows032) :
    ∃ rp rm : ℕ, sophieSuccessorRowCheck s true rp = true ∧ sophieSuccessorRowCheck s false rm = true :=
  paired_sophie_rows_checked witnessRows032_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearBothSophieWitnessTable
