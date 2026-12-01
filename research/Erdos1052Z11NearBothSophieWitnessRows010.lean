import Erdos1052Z11NearSophieWitnessRows010
import Erdos1052Z11NearPairedSophieRows

namespace OMA.Erdos1052Z11NearBothSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)
open OMA.Erdos1052Z11NearSophieWitnessTable (witnessRows010_checked)
open OMA.Erdos1052Z11NearPairedSophieRows (paired_sophie_rows_checked)

set_option maxRecDepth 23000
set_option maxHeartbeats 0
set_option exponentiation.threshold 65000

def bothSophieRows010 : List (ℕ × Bool × ℕ × ℕ) := [
  (24659, true, 7, 71), (24697, true, 23, 7874497), (24809, false, 241, 421),
  (24889, true, 59, 433), (24907, false, 37, 73), (24971, true, 7, 37),
  (24977, true, 59, 97), (25033, true, 67, 433), (25121, true, 59, 193),
  (25163, true, 7, 163), (25219, false, 71, 2593), (25243, true, 73, 110269),
  (25307, true, 7, 7109), (25339, false, 37, 73), (25577, true, 23, 241),
  (25603, true, 73, 1305253), (25657, true, 23, 433), (25667, false, 5, 7),
  (25747, false, 5, 73), (25763, true, 7, 37), (25801, false, 433, 45606643),
  (25841, true, 23, 97)
]

theorem bothSophieRows010_checked {s rFirst rOther : ℕ} {sign : Bool}
    (hMem : (s,sign,rFirst,rOther) ∈ bothSophieRows010) :
    ∃ rp rm : ℕ, sophieSuccessorRowCheck s true rp = true ∧ sophieSuccessorRowCheck s false rm = true :=
  paired_sophie_rows_checked witnessRows010_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearBothSophieWitnessTable
