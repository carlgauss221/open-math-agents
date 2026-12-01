import Erdos1052Z11NearSophieRowsWithPrimes

namespace OMA.Erdos1052Z11NearSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)

set_option maxRecDepth 24000
set_option maxHeartbeats 0

def witnessRows002 : List (ℕ × Bool × ℕ) := [
  (16619, true, 7), (16649, false, 241), (16747, true, 73),
  (16787, true, 7), (16811, true, 7), (16979, true, 7),
  (16987, false, 37)
]

theorem witnessRows002_checked : witnessRows002.all (fun row =>
    sophieSuccessorRowCheck row.1 row.2.1 row.2.2) = true := by
  apply OMA.Erdos1052Z11NearSophieRowsWithPrimes.near_sophie_rows_checked
  · decide +kernel
  · decide +kernel

end OMA.Erdos1052Z11NearSophieWitnessTable
