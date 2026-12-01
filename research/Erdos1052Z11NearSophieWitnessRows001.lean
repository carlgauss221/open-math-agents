import Erdos1052Z11NearSophieRowsWithPrimes

namespace OMA.Erdos1052Z11NearSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)

set_option maxRecDepth 24000
set_option maxHeartbeats 0

def witnessRows001 : List (ℕ × Bool × ℕ) := [
  (15289, true, 269), (15299, true, 7), (15331, false, 37),
  (15401, false, 241), (15427, false, 47), (15467, true, 7),
  (15497, false, 241), (15641, false, 241), (15667, false, 59),
  (15739, true, 73), (15859, false, 67), (15889, true, 23),
  (15937, true, 379), (16033, false, 1153), (16057, true, 67),
  (16067, true, 7), (16073, true, 23), (16187, true, 7),
  (16217, true, 157), (16267, false, 37), (16363, false, 59),
  (16369, false, 577), (16417, true, 23), (16451, true, 7),
  (16481, false, 193)
]

theorem witnessRows001_checked : witnessRows001.all (fun row =>
    sophieSuccessorRowCheck row.1 row.2.1 row.2.2) = true := by
  apply OMA.Erdos1052Z11NearSophieRowsWithPrimes.near_sophie_rows_checked
  · decide +kernel
  · decide +kernel

end OMA.Erdos1052Z11NearSophieWitnessTable
