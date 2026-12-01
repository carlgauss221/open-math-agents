import Erdos1052Z11NearSophieWitnessRows004
import Erdos1052Z11NearPairedSophieRows

namespace OMA.Erdos1052Z11NearBothSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)
open OMA.Erdos1052Z11NearSophieWitnessTable (witnessRows004_checked)
open OMA.Erdos1052Z11NearPairedSophieRows (paired_sophie_rows_checked)

set_option maxRecDepth 23000
set_option maxHeartbeats 0
set_option exponentiation.threshold 65000

def bothSophieRows004 : List (ℕ × Bool × ℕ × ℕ) := [
  (17011, false, 19163, 80191), (17107, false, 5, 73), (17377, true, 67, 1153),
  (17417, false, 241, 1027211), (17467, true, 73, 2677), (17483, true, 7, 37),
  (17489, true, 5, 97), (17579, true, 7, 4801), (17657, true, 23, 241),
  (17707, false, 37, 73), (17761, false, 1153, 8353), (17827, true, 73, 191),
  (17881, true, 157, 433), (17921, true, 23, 1376257), (18097, true, 23, 577),
  (18121, false, 433, 467), (18169, true, 67, 433), (18211, false, 37, 73),
  (18257, false, 97, 1747), (18371, true, 7, 47), (18433, true, 67, 3870721),
  (18457, false, 433, 443)
]

theorem bothSophieRows004_checked {s rFirst rOther : ℕ} {sign : Bool}
    (hMem : (s,sign,rFirst,rOther) ∈ bothSophieRows004) :
    ∃ rp rm : ℕ, sophieSuccessorRowCheck s true rp = true ∧ sophieSuccessorRowCheck s false rm = true :=
  paired_sophie_rows_checked witnessRows004_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearBothSophieWitnessTable
