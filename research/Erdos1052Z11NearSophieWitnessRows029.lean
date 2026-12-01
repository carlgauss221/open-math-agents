import Erdos1052Z11NearSophieRowsWithPrimes

namespace OMA.Erdos1052Z11NearSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)

set_option maxRecDepth 24000
set_option maxHeartbeats 0

def witnessRows029 : List (ℕ × Bool × ℕ) := [
  (43411, false, 37), (43457, true, 2267), (43499, true, 7),
  (43579, false, 47), (43649, true, 5), (43651, true, 271),
  (43777, true, 67), (43793, true, 23), (43867, false, 5),
  (43889, true, 5), (44027, false, 5), (44041, true, 67),
  (44131, false, 37), (44249, true, 103), (44257, false, 1153),
  (44267, true, 7), (44281, false, 1297), (44483, true, 7),
  (44497, true, 23), (44507, true, 7), (44579, true, 7),
  (44651, true, 7), (44683, false, 47), (44699, true, 7),
  (44819, true, 7)
]

theorem witnessRows029_checked : witnessRows029.all (fun row =>
    sophieSuccessorRowCheck row.1 row.2.1 row.2.2) = true := by
  apply OMA.Erdos1052Z11NearSophieRowsWithPrimes.near_sophie_rows_checked
  · decide +kernel
  · decide +kernel

end OMA.Erdos1052Z11NearSophieWitnessTable
