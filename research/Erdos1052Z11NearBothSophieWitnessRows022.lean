import Erdos1052Z11NearSophieWitnessRows022
import Erdos1052Z11NearPairedSophieRows

namespace OMA.Erdos1052Z11NearBothSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)
open OMA.Erdos1052Z11NearSophieWitnessTable (witnessRows022_checked)
open OMA.Erdos1052Z11NearPairedSophieRows (paired_sophie_rows_checked)

set_option maxRecDepth 23000
set_option maxHeartbeats 0
set_option exponentiation.threshold 65000

def bothSophieRows022 : List (ℕ × Bool × ℕ × ℕ) := [
  (37337, false, 241, 661), (37369, true, 23, 1297), (37379, true, 7, 7573),
  (37483, true, 73, 379), (37489, true, 5, 577), (37507, false, 37, 73),
  (37537, true, 23, 1153), (37547, false, 5, 7), (37571, true, 7, 37),
  (37811, true, 7, 5826533), (37907, false, 5, 7), (37987, true, 73, 10847),
  (38153, true, 23, 241), (38201, true, 59, 241), (38371, false, 37, 73),
  (38393, false, 241, 311), (38449, true, 5, 10369), (38611, false, 47, 1783),
  (38651, true, 7, 37), (38699, true, 7, 4651)
]

theorem bothSophieRows022_checked {s rFirst rOther : ℕ} {sign : Bool}
    (hMem : (s,sign,rFirst,rOther) ∈ bothSophieRows022) :
    ∃ rp rm : ℕ, sophieSuccessorRowCheck s true rp = true ∧ sophieSuccessorRowCheck s false rm = true :=
  paired_sophie_rows_checked witnessRows022_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearBothSophieWitnessTable
