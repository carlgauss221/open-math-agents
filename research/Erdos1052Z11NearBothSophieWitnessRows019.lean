import Erdos1052Z11NearSophieWitnessRows019
import Erdos1052Z11NearPairedSophieRows

namespace OMA.Erdos1052Z11NearBothSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)
open OMA.Erdos1052Z11NearSophieWitnessTable (witnessRows019_checked)
open OMA.Erdos1052Z11NearPairedSophieRows (paired_sophie_rows_checked)

set_option maxRecDepth 23000
set_option maxHeartbeats 0
set_option exponentiation.threshold 65000

def bothSophieRows019 : List (ℕ × Bool × ℕ × ℕ) := [
  (33827, true, 7, 37), (33851, true, 7, 59), (33889, true, 5, 1153),
  (33923, true, 7, 317), (33931, true, 271, 1774067), (33937, true, 23, 577),
  (34019, true, 7, 5479), (34123, false, 37, 73), (34129, true, 5, 10369),
  (34217, true, 199, 241), (34267, false, 37, 73), (34273, true, 67, 12097),
  (34337, false, 193, 443), (34649, true, 5, 241), (34651, true, 271, 126041),
  (34667, true, 7, 463), (34721, true, 23, 193), (34739, true, 7, 71),
  (34763, true, 7, 37), (34883, true, 7, 163)
]

theorem bothSophieRows019_checked {s rFirst rOther : ℕ} {sign : Bool}
    (hMem : (s,sign,rFirst,rOther) ∈ bothSophieRows019) :
    ∃ rp rm : ℕ, sophieSuccessorRowCheck s true rp = true ∧ sophieSuccessorRowCheck s false rm = true :=
  paired_sophie_rows_checked witnessRows019_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearBothSophieWitnessTable
