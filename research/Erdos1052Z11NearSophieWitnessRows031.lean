import Erdos1052Z11NearSophieRowsWithPrimes

namespace OMA.Erdos1052Z11NearSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)

set_option maxRecDepth 24000
set_option maxHeartbeats 0

def witnessRows031 : List (ℕ × Bool × ℕ) := [
  (46051, true, 73), (46099, true, 10639), (46219, false, 37),
  (46273, true, 157), (46337, true, 23), (46441, false, 1297),
  (46451, true, 7), (46499, true, 7), (46523, true, 7),
  (46601, true, 23), (46619, true, 7), (46633, false, 433),
  (46643, true, 7), (46649, false, 241), (46811, true, 7),
  (47017, true, 59), (47041, true, 23), (47057, false, 97),
  (47123, true, 7), (47137, true, 23), (47147, true, 7),
  (47161, true, 59), (47353, true, 311), (47363, true, 7),
  (47417, true, 157)
]

theorem witnessRows031_checked : witnessRows031.all (fun row =>
    sophieSuccessorRowCheck row.1 row.2.1 row.2.2) = true := by
  apply OMA.Erdos1052Z11NearSophieRowsWithPrimes.near_sophie_rows_checked
  · decide +kernel
  · decide +kernel

end OMA.Erdos1052Z11NearSophieWitnessTable
