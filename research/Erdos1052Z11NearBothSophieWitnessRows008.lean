import Erdos1052Z11NearSophieWitnessRows008
import Erdos1052Z11NearPairedSophieRows

namespace OMA.Erdos1052Z11NearBothSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)
open OMA.Erdos1052Z11NearSophieWitnessTable (witnessRows008_checked)
open OMA.Erdos1052Z11NearPairedSophieRows (paired_sophie_rows_checked)

set_option maxRecDepth 23000
set_option maxHeartbeats 0
set_option exponentiation.threshold 65000

def bothSophieRows008 : List (ℕ × Bool × ℕ × ℕ) := [
  (21937, true, 157, 577), (21977, false, 241, 1277), (22003, true, 73, 487),
  (22091, true, 7, 37), (22273, true, 311, 18433), (22283, true, 7, 1607),
  (22409, true, 23, 241), (22441, false, 433, 7309), (22481, false, 97, 331127),
  (22483, false, 59, 67447), (22531, false, 37, 73), (22571, true, 7, 163),
  (22691, true, 7, 881), (22739, true, 7, 37), (22769, false, 97, 157),
  (22811, true, 7, 37), (22817, false, 193, 661), (22859, true, 7, 59),
  (22961, false, 97, 19079), (23027, true, 7, 37), (23081, true, 157, 241),
  (23099, true, 7, 37)
]

theorem bothSophieRows008_checked {s rFirst rOther : ℕ} {sign : Bool}
    (hMem : (s,sign,rFirst,rOther) ∈ bothSophieRows008) :
    ∃ rp rm : ℕ, sophieSuccessorRowCheck s true rp = true ∧ sophieSuccessorRowCheck s false rm = true :=
  paired_sophie_rows_checked witnessRows008_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearBothSophieWitnessTable
