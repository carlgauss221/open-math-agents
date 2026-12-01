import Erdos1052Z11NearSophieWitnessRows029
import Erdos1052Z11NearPairedSophieRows

namespace OMA.Erdos1052Z11NearBothSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)
open OMA.Erdos1052Z11NearSophieWitnessTable (witnessRows029_checked)
open OMA.Erdos1052Z11NearPairedSophieRows (paired_sophie_rows_checked)

set_option maxRecDepth 23000
set_option maxHeartbeats 0
set_option exponentiation.threshold 65000

def bothSophieRows029 : List (ℕ × Bool × ℕ × ℕ) := [
  (43411, false, 37, 73), (43499, true, 7, 505399), (43579, false, 47, 487),
  (43649, true, 5, 769), (43651, true, 271, 443), (43793, true, 23, 97),
  (43867, false, 5, 262657), (43889, true, 5, 97), (44027, false, 5, 7),
  (44041, true, 67, 433), (44131, false, 37, 73), (44249, true, 103, 241),
  (44267, true, 7, 37), (44281, false, 1297, 19259), (44483, true, 7, 37),
  (44497, true, 23, 10369), (44507, true, 7, 1153), (44579, true, 7, 14249),
  (44683, false, 47, 73), (44699, true, 7, 37), (44819, true, 7, 71)
]

theorem bothSophieRows029_checked {s rFirst rOther : ℕ} {sign : Bool}
    (hMem : (s,sign,rFirst,rOther) ∈ bothSophieRows029) :
    ∃ rp rm : ℕ, sophieSuccessorRowCheck s true rp = true ∧ sophieSuccessorRowCheck s false rm = true :=
  paired_sophie_rows_checked witnessRows029_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearBothSophieWitnessTable
