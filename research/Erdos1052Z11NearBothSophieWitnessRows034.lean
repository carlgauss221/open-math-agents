import Erdos1052Z11NearSophieWitnessRows034
import Erdos1052Z11NearPairedSophieRows

namespace OMA.Erdos1052Z11NearBothSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)
open OMA.Erdos1052Z11NearSophieWitnessTable (witnessRows034_checked)
open OMA.Erdos1052Z11NearPairedSophieRows (paired_sophie_rows_checked)

set_option maxRecDepth 23000
set_option maxHeartbeats 0
set_option exponentiation.threshold 65000

def bothSophieRows034 : List (ℕ × Bool × ℕ × ℕ) := [
  (50129, true, 23, 97), (50153, true, 223, 241), (50377, true, 67, 433),
  (50387, true, 7, 37), (50441, false, 241, 839), (50459, true, 7, 37),
  (50539, false, 37, 73), (50587, true, 73, 31321), (50707, false, 67, 487),
  (50723, true, 7, 443), (50777, true, 103, 241), (50867, true, 7, 36587),
  (50873, true, 59, 241), (50993, false, 97, 23597369), (51001, true, 23, 433),
  (51137, true, 2473, 36097), (51203, true, 7, 3114211), (51217, false, 577, 9839),
  (51257, false, 241, 20089), (51427, false, 5, 154279), (51449, true, 23, 241),
  (51473, false, 97, 157), (51521, false, 26881, 10560421), (51563, true, 7, 4931),
  (51577, true, 157, 433)
]

theorem bothSophieRows034_checked {s rFirst rOther : ℕ} {sign : Bool}
    (hMem : (s,sign,rFirst,rOther) ∈ bothSophieRows034) :
    ∃ rp rm : ℕ, sophieSuccessorRowCheck s true rp = true ∧ sophieSuccessorRowCheck s false rm = true :=
  paired_sophie_rows_checked witnessRows034_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearBothSophieWitnessTable
