import Erdos1052Z11NearSophieRowsWithPrimes

namespace OMA.Erdos1052Z11NearSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)

set_option maxRecDepth 24000
set_option maxHeartbeats 0

def witnessRows017 : List (ℕ × Bool × ℕ) := [
  (31513, false, 433), (31601, false, 97), (31627, false, 5),
  (31643, true, 7), (31667, true, 7), (31699, false, 67),
  (31721, false, 241), (31729, true, 23), (31817, true, 23),
  (31883, true, 7), (32003, true, 7), (32057, false, 241),
  (32089, true, 23), (32099, true, 7), (32233, true, 157),
  (32251, false, 37), (32363, true, 7), (32369, false, 97),
  (32467, false, 37), (32491, false, 67), (32497, false, 577),
  (32561, false, 97), (32579, true, 7), (32603, true, 7),
  (32609, true, 23)
]

theorem witnessRows017_checked : witnessRows017.all (fun row =>
    sophieSuccessorRowCheck row.1 row.2.1 row.2.2) = true := by
  apply OMA.Erdos1052Z11NearSophieRowsWithPrimes.near_sophie_rows_checked
  · decide +kernel
  · decide +kernel

end OMA.Erdos1052Z11NearSophieWitnessTable
