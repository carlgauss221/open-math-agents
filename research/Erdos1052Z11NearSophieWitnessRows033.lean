import Erdos1052Z11NearSophieRowsWithPrimes

namespace OMA.Erdos1052Z11NearSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)

set_option maxRecDepth 24000
set_option maxHeartbeats 0

def witnessRows033 : List (ℕ × Bool × ℕ) := [
  (48883, false, 37), (48889, true, 23), (49019, true, 7),
  (49043, true, 7), (49057, true, 67), (49081, true, 157),
  (49123, false, 67), (49171, false, 37), (49193, false, 241),
  (49201, true, 379), (49417, true, 23), (49451, true, 7),
  (49481, true, 59), (49499, true, 7), (49529, false, 241),
  (49531, false, 37), (49547, false, 5), (49627, false, 59),
  (49667, true, 7), (49787, true, 7), (49891, false, 37),
  (49921, true, 421), (49937, false, 97), (49993, false, 433),
  (50051, true, 7)
]

theorem witnessRows033_checked : witnessRows033.all (fun row =>
    sophieSuccessorRowCheck row.1 row.2.1 row.2.2) = true := by
  apply OMA.Erdos1052Z11NearSophieRowsWithPrimes.near_sophie_rows_checked
  · decide +kernel
  · decide +kernel

end OMA.Erdos1052Z11NearSophieWitnessTable
