import Erdos1052Z11NearSophieWitnessRows031
import Erdos1052Z11NearPairedSophieRows

namespace OMA.Erdos1052Z11NearBothSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)
open OMA.Erdos1052Z11NearSophieWitnessTable (witnessRows031_checked)
open OMA.Erdos1052Z11NearPairedSophieRows (paired_sophie_rows_checked)

set_option maxRecDepth 23000
set_option maxHeartbeats 0
set_option exponentiation.threshold 65000

def bothSophieRows031 : List (ℕ × Bool × ℕ × ℕ) := [
  (46219, false, 37, 73), (46273, true, 157, 3457), (46441, false, 1297, 6763),
  (46451, true, 7, 709), (46499, true, 7, 37), (46523, true, 7, 47),
  (46601, true, 23, 241), (46619, true, 7, 13457), (46633, false, 433, 4931),
  (46643, true, 7, 37), (46649, false, 241, 421), (46811, true, 7, 1153),
  (47017, true, 59, 33975937), (47041, true, 23, 3457), (47123, true, 7, 2271791),
  (47137, true, 23, 1153), (47147, true, 7, 37), (47161, true, 59, 2161),
  (47353, true, 311, 433), (47363, true, 7, 37), (47417, true, 157, 241)
]

theorem bothSophieRows031_checked {s rFirst rOther : ℕ} {sign : Bool}
    (hMem : (s,sign,rFirst,rOther) ∈ bothSophieRows031) :
    ∃ rp rm : ℕ, sophieSuccessorRowCheck s true rp = true ∧ sophieSuccessorRowCheck s false rm = true :=
  paired_sophie_rows_checked witnessRows031_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) hMem

end OMA.Erdos1052Z11NearBothSophieWitnessTable
