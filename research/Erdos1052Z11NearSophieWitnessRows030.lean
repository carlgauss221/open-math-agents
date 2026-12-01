import Erdos1052Z11NearSophieRowsWithPrimes

namespace OMA.Erdos1052Z11NearSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)

set_option maxRecDepth 24000
set_option maxHeartbeats 0

def witnessRows030 : List (ℕ × Bool × ℕ) := [
  (44867, true, 7), (44939, true, 7), (44963, true, 7),
  (44987, true, 7), (45083, true, 7), (45121, true, 223),
  (45131, true, 7), (45161, true, 59), (45259, true, 73),
  (45281, true, 23), (45307, false, 5), (45329, false, 97),
  (45361, true, 67), (45433, false, 817777), (45491, true, 7),
  (45497, false, 241), (45641, true, 23), (45691, false, 67),
  (45737, true, 163), (45779, true, 7), (45817, true, 23),
  (45827, true, 7), (45833, false, 241), (45953, false, 769),
  (46049, true, 5)
]

theorem witnessRows030_checked : witnessRows030.all (fun row =>
    sophieSuccessorRowCheck row.1 row.2.1 row.2.2) = true := by
  apply OMA.Erdos1052Z11NearSophieRowsWithPrimes.near_sophie_rows_checked
  · decide +kernel
  · decide +kernel

end OMA.Erdos1052Z11NearSophieWitnessTable
