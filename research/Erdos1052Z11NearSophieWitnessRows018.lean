import Erdos1052Z11NearSophieRowsWithPrimes

namespace OMA.Erdos1052Z11NearSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)

set_option maxRecDepth 24000
set_option maxHeartbeats 0

def witnessRows018 : List (ℕ × Bool × ℕ) := [
  (32611, false, 37), (32633, true, 59), (32713, false, 433),
  (32771, true, 7), (32779, false, 71), (32801, false, 193),
  (32843, true, 7), (32987, true, 7), (33049, true, 23),
  (33073, false, 577), (33113, false, 241), (33161, false, 241),
  (33203, true, 7), (33211, true, 487), (33329, true, 59),
  (33353, false, 241), (33457, false, 577), (33529, true, 5),
  (33547, false, 37), (33587, true, 7), (33601, true, 2377),
  (33641, true, 103), (33721, false, 433), (33739, true, 73),
  (33809, true, 5)
]

theorem witnessRows018_checked : witnessRows018.all (fun row =>
    sophieSuccessorRowCheck row.1 row.2.1 row.2.2) = true := by
  apply OMA.Erdos1052Z11NearSophieRowsWithPrimes.near_sophie_rows_checked
  · decide +kernel
  · decide +kernel

end OMA.Erdos1052Z11NearSophieWitnessTable
