import Erdos1052Z11NearSophieRowsWithPrimes

namespace OMA.Erdos1052Z11NearSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)

set_option maxRecDepth 24000
set_option maxHeartbeats 0

def witnessRows009 : List (ℕ × Bool × ℕ) := [
  (23203, false, 191), (23227, true, 73), (23251, false, 37),
  (23291, true, 7), (23297, false, 419329), (23321, false, 241),
  (23497, true, 59), (23531, true, 7), (23539, false, 37),
  (23603, true, 7), (23609, true, 5), (23627, false, 5),
  (23633, true, 23), (23747, true, 7), (23753, false, 241),
  (23801, false, 241), (23819, true, 7), (23971, false, 37),
  (24043, false, 37), (24049, true, 59), (24179, true, 7),
  (24329, true, 157), (24371, true, 7), (24379, false, 71),
  (24419, true, 7)
]

theorem witnessRows009_checked : witnessRows009.all (fun row =>
    sophieSuccessorRowCheck row.1 row.2.1 row.2.2) = true := by
  apply OMA.Erdos1052Z11NearSophieRowsWithPrimes.near_sophie_rows_checked
  · decide +kernel
  · decide +kernel

end OMA.Erdos1052Z11NearSophieWitnessTable
