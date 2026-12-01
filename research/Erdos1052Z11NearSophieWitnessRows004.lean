import Erdos1052Z11NearSophieRowsWithPrimes

namespace OMA.Erdos1052Z11NearSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)

set_option maxRecDepth 24000
set_option maxHeartbeats 0

def witnessRows004 : List (ℕ × Bool × ℕ) := [
  (17011, false, 19163), (17107, false, 5), (17377, true, 67),
  (17401, false, 433), (17417, false, 241), (17467, true, 73),
  (17483, true, 7), (17489, true, 5), (17497, false, 839809),
  (17579, true, 7), (17657, true, 23), (17683, true, 73),
  (17707, false, 37), (17761, false, 1153), (17827, true, 73),
  (17881, true, 157), (17921, true, 23), (18097, true, 23),
  (18121, false, 433), (18169, true, 67), (18211, false, 37),
  (18257, false, 97), (18371, true, 7), (18433, true, 67),
  (18457, false, 433)
]

theorem witnessRows004_checked : witnessRows004.all (fun row =>
    sophieSuccessorRowCheck row.1 row.2.1 row.2.2) = true := by
  apply OMA.Erdos1052Z11NearSophieRowsWithPrimes.near_sophie_rows_checked
  · decide +kernel
  · decide +kernel

end OMA.Erdos1052Z11NearSophieWitnessTable
