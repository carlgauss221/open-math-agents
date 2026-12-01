import Erdos1052Z11NearSophieRowsWithPrimes

namespace OMA.Erdos1052Z11NearSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)

set_option maxRecDepth 24000
set_option maxHeartbeats 0

def witnessRows007 : List (ℕ × Bool × ℕ) := [
  (20947, false, 37), (21017, false, 241), (21019, false, 37),
  (21067, false, 5), (21107, true, 7), (21121, true, 971),
  (21179, true, 7), (21193, false, 433), (21211, true, 73),
  (21227, true, 7), (21323, true, 7), (21419, true, 7),
  (21481, false, 433), (21563, true, 7), (21577, false, 433),
  (21601, true, 67), (21611, true, 7), (21617, true, 23),
  (21649, false, 577), (21683, true, 7), (21713, false, 97),
  (21739, false, 37), (21817, false, 1297), (21841, false, 577),
  (21881, true, 23)
]

theorem witnessRows007_checked : witnessRows007.all (fun row =>
    sophieSuccessorRowCheck row.1 row.2.1 row.2.2) = true := by
  apply OMA.Erdos1052Z11NearSophieRowsWithPrimes.near_sophie_rows_checked
  · decide +kernel
  · decide +kernel

end OMA.Erdos1052Z11NearSophieWitnessTable
