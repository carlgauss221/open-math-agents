import Erdos1052Z11NearSophieWitnessRows009
import Erdos1052Z11NearPairedSophieRows

namespace OMA.Erdos1052Z11NearBothSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)
open OMA.Erdos1052Z11NearSophieWitnessTable (witnessRows009_checked)
open OMA.Erdos1052Z11NearPairedSophieRows (paired_sophie_rows_checked)

set_option maxRecDepth 23000
set_option maxHeartbeats 0
set_option exponentiation.threshold 65000

def bothSophieRows009 : List (ℕ × Bool × ℕ × ℕ) := [
  (23203, false, 191, 262657), (23227, true, 73, 1307), (23251, false, 37, 73),
  (23291, true, 7, 20507), (23321, false, 241, 1601527), (23497, true, 59, 433),
  (23531, true, 7, 37), (23539, false, 37, 73), (23603, true, 7, 37),
  (23609, true, 5, 241), (23627, false, 5, 7), (23633, true, 23, 97),
  (23747, true, 7, 37), (23753, false, 241, 1511), (23801, false, 241, 34123391),
  (23819, true, 7, 37), (23971, false, 37, 73), (24043, false, 37, 73),
  (24179, true, 7, 37), (24329, true, 157, 241), (24379, false, 71, 73),
  (24419, true, 7, 971)
]

theorem bothSophieRows009_checked {s rFirst rOther : ℕ} {sign : Bool}
    (hMem : (s,sign,rFirst,rOther) ∈ bothSophieRows009) :
    ∃ rp rm : ℕ, sophieSuccessorRowCheck s true rp = true ∧ sophieSuccessorRowCheck s false rm = true :=
  paired_sophie_rows_checked witnessRows009_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearBothSophieWitnessTable
