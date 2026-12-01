import Erdos1052Z11NearSophieRowsWithPrimes

namespace OMA.Erdos1052Z11NearSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)

set_option maxRecDepth 24000
set_option maxHeartbeats 0

def witnessRows036 : List (ℕ × Bool × ℕ) := [
  (53633, true, 103), (53731, true, 2593), (53897, false, 241),
  (54091, true, 271), (54193, false, 577), (54251, true, 7),
  (54371, true, 7), (54401, false, 769), (54403, false, 67),
  (54409, true, 5), (54419, true, 7), (54563, true, 7)
]

theorem witnessRows036_checked : witnessRows036.all (fun row =>
    sophieSuccessorRowCheck row.1 row.2.1 row.2.2) = true := by
  apply OMA.Erdos1052Z11NearSophieRowsWithPrimes.near_sophie_rows_checked
  · decide +kernel
  · decide +kernel

end OMA.Erdos1052Z11NearSophieWitnessTable
