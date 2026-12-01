import Erdos1052Z11NearSophieRowsWithPrimes

namespace OMA.Erdos1052Z11NearSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)

set_option maxRecDepth 24000
set_option maxHeartbeats 0

def witnessRows012 : List (ℕ × Bool × ℕ) := [
  (26849, false, 193), (26891, true, 7), (26921, false, 241),
  (26947, false, 67), (27011, true, 7), (27017, false, 241),
  (27059, true, 7), (27067, false, 37), (27211, false, 37),
  (27281, false, 97), (27299, true, 7), (27329, true, 23),
  (27361, true, 223), (27409, true, 67), (27449, true, 157),
  (27529, true, 59), (27673, true, 59), (27689, true, 23),
  (27803, true, 7), (27809, false, 193), (27947, false, 5),
  (27961, false, 433), (28019, true, 7), (28201, true, 67),
  (28211, true, 7)
]

theorem witnessRows012_checked : witnessRows012.all (fun row =>
    sophieSuccessorRowCheck row.1 row.2.1 row.2.2) = true := by
  apply OMA.Erdos1052Z11NearSophieRowsWithPrimes.near_sophie_rows_checked
  · decide +kernel
  · decide +kernel

end OMA.Erdos1052Z11NearSophieWitnessTable
