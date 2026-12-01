import Erdos1052Z11NearSophieWitnessRows033
import Erdos1052Z11NearPairedSophieRows

namespace OMA.Erdos1052Z11NearBothSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)
open OMA.Erdos1052Z11NearSophieWitnessTable (witnessRows033_checked)
open OMA.Erdos1052Z11NearPairedSophieRows (paired_sophie_rows_checked)

set_option maxRecDepth 23000
set_option maxHeartbeats 0
set_option exponentiation.threshold 65000

def bothSophieRows033 : List (ℕ × Bool × ℕ × ℕ) := [
  (48883, false, 37, 73), (48889, true, 23, 293329), (49019, true, 7, 37),
  (49043, true, 7, 191), (49057, true, 67, 1153), (49081, true, 157, 433),
  (49123, false, 67, 262657), (49171, false, 37, 73), (49201, true, 379, 577),
  (49417, true, 23, 433), (49451, true, 7, 37), (49481, true, 59, 241),
  (49499, true, 7, 2423), (49529, false, 241, 797), (49531, false, 37, 73),
  (49547, false, 5, 7), (49627, false, 59, 2593), (49667, true, 7, 37),
  (49787, true, 7, 163), (49891, false, 37, 73), (49921, true, 421, 18433),
  (49937, false, 97, 229139), (49993, false, 433, 983), (50051, true, 7, 174443)
]

theorem bothSophieRows033_checked {s rFirst rOther : ℕ} {sign : Bool}
    (hMem : (s,sign,rFirst,rOther) ∈ bothSophieRows033) :
    ∃ rp rm : ℕ, sophieSuccessorRowCheck s true rp = true ∧ sophieSuccessorRowCheck s false rm = true :=
  paired_sophie_rows_checked witnessRows033_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearBothSophieWitnessTable
