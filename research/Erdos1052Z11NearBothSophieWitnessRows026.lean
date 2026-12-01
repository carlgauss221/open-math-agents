import Erdos1052Z11NearSophieWitnessRows026
import Erdos1052Z11NearPairedSophieRows

namespace OMA.Erdos1052Z11NearBothSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)
open OMA.Erdos1052Z11NearSophieWitnessTable (witnessRows026_checked)
open OMA.Erdos1052Z11NearPairedSophieRows (paired_sophie_rows_checked)

set_option maxRecDepth 23000
set_option maxHeartbeats 0
set_option exponentiation.threshold 65000

def bothSophieRows026 : List (ℕ × Bool × ℕ × ℕ) := [
  (39883, false, 37, 73), (39929, true, 157, 241), (39979, true, 262657, 266447),
  (40129, true, 379, 3457), (40241, false, 97, 157), (40289, true, 59, 193),
  (40387, false, 37, 73), (40427, false, 5, 7), (40433, true, 59, 97),
  (40507, true, 73, 379), (40531, false, 37, 73), (40577, true, 103, 769),
  (40763, true, 7, 3347), (40771, true, 2593, 7001), (40819, false, 37, 73),
  (40883, true, 7, 37), (41017, true, 269, 433), (41057, true, 23, 193),
  (41179, false, 37, 73), (41233, true, 23, 577)
]

theorem bothSophieRows026_checked {s rFirst rOther : ℕ} {sign : Bool}
    (hMem : (s,sign,rFirst,rOther) ∈ bothSophieRows026) :
    ∃ rp rm : ℕ, sophieSuccessorRowCheck s true rp = true ∧ sophieSuccessorRowCheck s false rm = true :=
  paired_sophie_rows_checked witnessRows026_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearBothSophieWitnessTable
