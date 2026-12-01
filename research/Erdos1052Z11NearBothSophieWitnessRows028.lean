import Erdos1052Z11NearSophieWitnessRows028
import Erdos1052Z11NearPairedSophieRows

namespace OMA.Erdos1052Z11NearBothSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)
open OMA.Erdos1052Z11NearSophieWitnessTable (witnessRows028_checked)
open OMA.Erdos1052Z11NearPairedSophieRows (paired_sophie_rows_checked)

set_option maxRecDepth 23000
set_option maxHeartbeats 0
set_option exponentiation.threshold 65000

def bothSophieRows028 : List (ℕ × Bool × ℕ × ℕ) := [
  (42281, false, 241, 6781), (42283, false, 14221, 39367), (42307, false, 5, 73),
  (42323, true, 7, 37), (42331, false, 37, 73), (42403, false, 37, 73),
  (42443, true, 7, 9403), (42451, true, 73, 5920399), (42571, true, 271, 19194421),
  (42641, true, 23, 97), (42643, false, 13049, 44497), (42649, true, 23, 433),
  (42683, true, 7, 37), (42787, false, 67, 262657), (42953, false, 241, 533371),
  (43067, false, 5, 7), (43201, true, 421, 103681), (43291, true, 271, 449),
  (43321, false, 433, 7309), (43331, true, 7, 37)
]

theorem bothSophieRows028_checked {s rFirst rOther : ℕ} {sign : Bool}
    (hMem : (s,sign,rFirst,rOther) ∈ bothSophieRows028) :
    ∃ rp rm : ℕ, sophieSuccessorRowCheck s true rp = true ∧ sophieSuccessorRowCheck s false rm = true :=
  paired_sophie_rows_checked witnessRows028_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearBothSophieWitnessTable
