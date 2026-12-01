import Erdos1052Z11NearSophieWitnessRows014
import Erdos1052Z11NearPairedSophieRows

namespace OMA.Erdos1052Z11NearBothSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)
open OMA.Erdos1052Z11NearSophieWitnessTable (witnessRows014_checked)
open OMA.Erdos1052Z11NearPairedSophieRows (paired_sophie_rows_checked)

set_option maxRecDepth 23000
set_option maxHeartbeats 0
set_option exponentiation.threshold 65000

def bothSophieRows014 : List (ℕ × Bool × ℕ × ℕ) := [
  (29209, true, 5, 433), (29297, true, 59, 97), (29387, true, 7, 3023),
  (29401, false, 433, 1049), (29411, true, 7, 47), (29587, false, 37, 73),
  (29833, false, 433, 5237), (29867, true, 7, 37), (29921, false, 193, 991),
  (30097, true, 1907, 17515873), (30137, false, 241, 4423), (30161, false, 97, 6707629),
  (30203, true, 7, 35952877), (30241, true, 23, 72577), (30259, false, 71, 262657),
  (30403, false, 797, 2593), (30467, true, 7, 2297), (30497, true, 23, 193),
  (30593, true, 23, 769), (30643, false, 67, 73)
]

theorem bothSophieRows014_checked {s rFirst rOther : ℕ} {sign : Bool}
    (hMem : (s,sign,rFirst,rOther) ∈ bothSophieRows014) :
    ∃ rp rm : ℕ, sophieSuccessorRowCheck s true rp = true ∧ sophieSuccessorRowCheck s false rm = true :=
  paired_sophie_rows_checked witnessRows014_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearBothSophieWitnessTable
