import Erdos1052Z11NearSophieWitnessRows018
import Erdos1052Z11NearPairedSophieRows

namespace OMA.Erdos1052Z11NearBothSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)
open OMA.Erdos1052Z11NearSophieWitnessTable (witnessRows018_checked)
open OMA.Erdos1052Z11NearPairedSophieRows (paired_sophie_rows_checked)

set_option maxRecDepth 23000
set_option maxHeartbeats 0
set_option exponentiation.threshold 65000

def bothSophieRows018 : List (ℕ × Bool × ℕ × ℕ) := [
  (32611, false, 37, 73), (32633, true, 59, 241), (32713, false, 433, 43481491),
  (32771, true, 7, 7001), (32779, false, 71, 2593), (32801, false, 193, 2161),
  (32987, true, 7, 449), (33049, true, 23, 139969), (33113, false, 241, 1336487),
  (33203, true, 7, 62333329), (33329, true, 59, 97), (33353, false, 241, 16084391),
  (33457, false, 577, 929), (33529, true, 5, 433), (33547, false, 37, 73),
  (33587, true, 7, 163), (33601, true, 2377, 3457), (33641, true, 103, 241),
  (33721, false, 433, 2381), (33739, true, 73, 4337), (33809, true, 5, 97)
]

theorem bothSophieRows018_checked {s rFirst rOther : ℕ} {sign : Bool}
    (hMem : (s,sign,rFirst,rOther) ∈ bothSophieRows018) :
    ∃ rp rm : ℕ, sophieSuccessorRowCheck s true rp = true ∧ sophieSuccessorRowCheck s false rm = true :=
  paired_sophie_rows_checked witnessRows018_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearBothSophieWitnessTable
