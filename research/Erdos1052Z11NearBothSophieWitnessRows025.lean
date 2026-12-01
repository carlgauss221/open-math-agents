import Erdos1052Z11NearSophieWitnessRows025
import Erdos1052Z11NearPairedSophieRows

namespace OMA.Erdos1052Z11NearBothSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)
open OMA.Erdos1052Z11NearSophieWitnessTable (witnessRows025_checked)
open OMA.Erdos1052Z11NearPairedSophieRows (paired_sophie_rows_checked)

set_option maxRecDepth 23000
set_option maxHeartbeats 0
set_option exponentiation.threshold 65000

def bothSophieRows025 : List (ℕ × Bool × ℕ × ℕ) := [
  (38803, false, 37, 73), (38867, true, 7, 37), (38921, false, 241, 1650331),
  (38953, true, 23, 33975937), (38971, true, 271, 881), (38977, false, 3457, 6805159),
  (38993, false, 97, 157), (39019, false, 37, 73), (39043, true, 487, 509),
  (39097, true, 157, 1297), (39163, false, 37, 73), (39209, true, 23, 241),
  (39227, true, 7, 37), (39251, true, 7, 14083), (39323, true, 7, 1153),
  (39371, true, 7, 37), (39419, true, 7, 59), (39443, true, 7, 37),
  (39499, false, 71, 73), (39667, false, 37, 73), (39761, false, 97, 103),
  (39827, false, 5, 7), (39857, false, 97, 2557)
]

theorem bothSophieRows025_checked {s rFirst rOther : ℕ} {sign : Bool}
    (hMem : (s,sign,rFirst,rOther) ∈ bothSophieRows025) :
    ∃ rp rm : ℕ, sophieSuccessorRowCheck s true rp = true ∧ sophieSuccessorRowCheck s false rm = true :=
  paired_sophie_rows_checked witnessRows025_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearBothSophieWitnessTable
