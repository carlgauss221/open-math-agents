import Erdos1052Z11NearSophieRowsWithPrimes

namespace OMA.Erdos1052Z11NearSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)

set_option maxRecDepth 24000
set_option maxHeartbeats 0

def witnessRows015 : List (ℕ × Bool × ℕ) := [
  (30707, false, 5), (30713, false, 241), (30763, false, 317),
  (30803, true, 7), (30809, false, 241), (30841, true, 67),
  (30859, true, 73), (30881, true, 157), (30931, true, 73),
  (30971, true, 7), (30977, true, 59239), (31091, true, 7),
  (31121, true, 23), (31153, true, 59), (31193, true, 103),
  (31249, true, 2467), (31259, true, 7), (31267, false, 5),
  (31307, true, 7), (31321, false, 1297), (31337, false, 241),
  (31379, true, 7)
]

theorem witnessRows015_checked : witnessRows015.all (fun row =>
    sophieSuccessorRowCheck row.1 row.2.1 row.2.2) = true := by
  apply OMA.Erdos1052Z11NearSophieRowsWithPrimes.near_sophie_rows_checked
  · decide +kernel
  · decide +kernel

end OMA.Erdos1052Z11NearSophieWitnessTable
