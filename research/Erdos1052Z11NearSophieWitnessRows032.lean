import Erdos1052Z11NearSophieRowsWithPrimes

namespace OMA.Erdos1052Z11NearSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)

set_option maxRecDepth 24000
set_option maxHeartbeats 0

def witnessRows032 : List (ℕ × Bool × ℕ) := [
  (47419, true, 73), (47441, false, 97), (47459, true, 7),
  (47491, true, 73), (47609, true, 5), (47659, false, 37),
  (47713, true, 59), (47843, true, 7), (47857, true, 59),
  (47881, false, 2161), (47939, true, 7), (48073, false, 433),
  (48121, false, 433), (48163, false, 37), (48193, true, 23),
  (48259, false, 245909), (48353, true, 157), (48409, true, 59),
  (48449, true, 23), (48491, true, 7), (48497, false, 97),
  (48563, true, 7), (48673, true, 223), (48731, true, 7),
  (48859, false, 67)
]

theorem witnessRows032_checked : witnessRows032.all (fun row =>
    sophieSuccessorRowCheck row.1 row.2.1 row.2.2) = true := by
  apply OMA.Erdos1052Z11NearSophieRowsWithPrimes.near_sophie_rows_checked
  · decide +kernel
  · decide +kernel

end OMA.Erdos1052Z11NearSophieWitnessTable
