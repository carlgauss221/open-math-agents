import Erdos1052Z11NearSophieRowsWithPrimes

namespace OMA.Erdos1052Z11NearSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)

set_option maxRecDepth 24000
set_option maxHeartbeats 0

def witnessRows034 : List (ℕ × Bool × ℕ) := [
  (50129, true, 23), (50153, true, 223), (50377, true, 67),
  (50387, true, 7), (50441, false, 241), (50459, true, 7),
  (50539, false, 37), (50587, true, 73), (50707, false, 67),
  (50723, true, 7), (50777, true, 103), (50867, true, 7),
  (50873, true, 59), (50993, false, 97), (51001, true, 23),
  (51137, true, 2473), (51203, true, 7), (51217, false, 577),
  (51257, false, 241), (51427, false, 5), (51449, true, 23),
  (51473, false, 97), (51521, false, 26881), (51563, true, 7),
  (51577, true, 157)
]

theorem witnessRows034_checked : witnessRows034.all (fun row =>
    sophieSuccessorRowCheck row.1 row.2.1 row.2.2) = true := by
  apply OMA.Erdos1052Z11NearSophieRowsWithPrimes.near_sophie_rows_checked
  · decide +kernel
  · decide +kernel

end OMA.Erdos1052Z11NearSophieWitnessTable
