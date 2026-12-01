import Erdos1052Z11NearSophieWitnessRows030
import Erdos1052Z11NearPairedSophieRows

namespace OMA.Erdos1052Z11NearBothSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)
open OMA.Erdos1052Z11NearSophieWitnessTable (witnessRows030_checked)
open OMA.Erdos1052Z11NearPairedSophieRows (paired_sophie_rows_checked)

set_option maxRecDepth 23000
set_option maxHeartbeats 0
set_option exponentiation.threshold 65000

def bothSophieRows030 : List (ℕ × Bool × ℕ × ℕ) := [
  (44867, true, 7, 47), (44939, true, 7, 719), (44963, true, 7, 6451),
  (44987, true, 7, 37), (45083, true, 7, 449), (45121, true, 223, 3457),
  (45131, true, 7, 37), (45161, true, 59, 241), (45259, true, 73, 5897),
  (45281, true, 23, 193), (45307, false, 5, 2593), (45329, false, 97, 463),
  (45361, true, 67, 10194337), (45491, true, 7, 37), (45497, false, 241, 415603),
  (45641, true, 23, 241), (45691, false, 67, 73), (45737, true, 163, 241),
  (45779, true, 7, 37), (45817, true, 23, 433), (45827, true, 7, 59),
  (45833, false, 241, 311), (45953, false, 769, 971), (46049, true, 5, 193)
]

theorem bothSophieRows030_checked {s rFirst rOther : ℕ} {sign : Bool}
    (hMem : (s,sign,rFirst,rOther) ∈ bothSophieRows030) :
    ∃ rp rm : ℕ, sophieSuccessorRowCheck s true rp = true ∧ sophieSuccessorRowCheck s false rm = true :=
  paired_sophie_rows_checked witnessRows030_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearBothSophieWitnessTable
