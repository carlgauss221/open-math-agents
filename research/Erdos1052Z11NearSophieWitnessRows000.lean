import Erdos1052Z11NearSophieRowsWithPrimes

namespace OMA.Erdos1052Z11NearSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)

set_option maxRecDepth 24000
set_option maxHeartbeats 0

def witnessRows000 : List (ℕ × Bool × ℕ) := [
  (14243, true, 7), (14249, true, 5), (14251, false, 37),
  (14321, false, 97), (14387, true, 7), (14401, true, 23),
  (14411, true, 7), (14419, true, 487), (14449, true, 59),
  (14563, false, 13007), (14627, false, 5), (14657, true, 23),
  (14699, true, 7), (14731, true, 73), (14737, true, 67),
  (14753, true, 23), (14771, true, 7), (14779, true, 262657),
  (14891, true, 7), (14929, true, 23), (14939, true, 7),
  (14947, false, 5), (15017, true, 23), (15107, true, 7),
  (15233, true, 59)
]

theorem witnessRows000_checked : witnessRows000.all (fun row =>
    sophieSuccessorRowCheck row.1 row.2.1 row.2.2) = true := by
  apply OMA.Erdos1052Z11NearSophieRowsWithPrimes.near_sophie_rows_checked
  · decide +kernel
  · decide +kernel

end OMA.Erdos1052Z11NearSophieWitnessTable
