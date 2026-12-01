import Erdos1052Z11NearSophieWitnessRows000
import Erdos1052Z11NearPairedSophieRows

namespace OMA.Erdos1052Z11NearBothSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)
open OMA.Erdos1052Z11NearSophieWitnessTable (witnessRows000_checked)
open OMA.Erdos1052Z11NearPairedSophieRows (paired_sophie_rows_checked)

set_option maxRecDepth 23000
set_option maxHeartbeats 0
set_option exponentiation.threshold 65000

def bothSophieRows000 : List (ℕ × Bool × ℕ × ℕ) := [
  (14243, true, 7, 37), (14249, true, 5, 241), (14251, false, 37, 73),
  (14321, false, 97, 1277), (14387, true, 7, 37), (14419, true, 487, 6197),
  (14449, true, 59, 577), (14563, false, 13007, 262657), (14627, false, 5, 7),
  (14731, true, 73, 56401), (14737, true, 67, 577), (14753, true, 23, 193),
  (14771, true, 7, 881), (14779, true, 262657, 323951), (14891, true, 7, 37),
  (14929, true, 23, 577), (14939, true, 7, 241861), (14947, false, 5, 73),
  (15017, true, 23, 241), (15107, true, 7, 37), (15233, true, 59, 769)
]

theorem bothSophieRows000_checked {s rFirst rOther : ℕ} {sign : Bool}
    (hMem : (s,sign,rFirst,rOther) ∈ bothSophieRows000) :
    ∃ rp rm : ℕ, sophieSuccessorRowCheck s true rp = true ∧ sophieSuccessorRowCheck s false rm = true :=
  paired_sophie_rows_checked witnessRows000_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearBothSophieWitnessTable
