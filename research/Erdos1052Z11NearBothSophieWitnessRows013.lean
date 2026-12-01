import Erdos1052Z11NearSophieWitnessRows013
import Erdos1052Z11NearPairedSophieRows

namespace OMA.Erdos1052Z11NearBothSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)
open OMA.Erdos1052Z11NearSophieWitnessTable (witnessRows013_checked)
open OMA.Erdos1052Z11NearPairedSophieRows (paired_sophie_rows_checked)

set_option maxRecDepth 23000
set_option maxHeartbeats 0
set_option exponentiation.threshold 65000

def bothSophieRows013 : List (ℕ × Bool × ℕ × ℕ) := [
  (28283, true, 7, 37), (28289, true, 5, 769), (28307, true, 7, 47),
  (28387, false, 5, 57457), (28499, true, 7, 37), (28513, false, 746497, 35412437),
  (28547, false, 5, 7), (28571, true, 7, 37), (28579, false, 37, 73),
  (28627, true, 73, 643), (28643, true, 7, 37), (28649, true, 23, 241),
  (28771, true, 73, 7001), (28793, false, 241, 212633), (28817, false, 97, 929),
  (28843, true, 73, 778391), (28921, true, 23, 433), (28961, false, 193, 2381),
  (28979, true, 7, 59), (29027, true, 7, 37159), (29129, false, 241, 2753),
  (29147, true, 7, 37), (29153, true, 59, 193)
]

theorem bothSophieRows013_checked {s rFirst rOther : ℕ} {sign : Bool}
    (hMem : (s,sign,rFirst,rOther) ∈ bothSophieRows013) :
    ∃ rp rm : ℕ, sophieSuccessorRowCheck s true rp = true ∧ sophieSuccessorRowCheck s false rm = true :=
  paired_sophie_rows_checked witnessRows013_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearBothSophieWitnessTable
