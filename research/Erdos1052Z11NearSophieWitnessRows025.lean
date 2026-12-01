import Erdos1052Z11NearSophieRowsWithPrimes

namespace OMA.Erdos1052Z11NearSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)

set_option maxRecDepth 24000
set_option maxHeartbeats 0

def witnessRows025 : List (ℕ × Bool × ℕ) := [
  (38803, false, 37), (38867, true, 7), (38891, true, 7),
  (38921, false, 241), (38953, true, 23), (38971, true, 271),
  (38977, false, 3457), (38993, false, 97), (39019, false, 37),
  (39043, true, 487), (39097, true, 157), (39163, false, 37),
  (39209, true, 23), (39227, true, 7), (39241, false, 2161),
  (39251, true, 7), (39323, true, 7), (39371, true, 7),
  (39419, true, 7), (39443, true, 7), (39499, false, 71),
  (39667, false, 37), (39761, false, 97), (39827, false, 5),
  (39857, false, 97)
]

theorem witnessRows025_checked : witnessRows025.all (fun row =>
    sophieSuccessorRowCheck row.1 row.2.1 row.2.2) = true := by
  apply OMA.Erdos1052Z11NearSophieRowsWithPrimes.near_sophie_rows_checked
  · decide +kernel
  · decide +kernel

end OMA.Erdos1052Z11NearSophieWitnessTable
