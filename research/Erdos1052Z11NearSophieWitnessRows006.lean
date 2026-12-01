import Erdos1052Z11NearSophieRowsWithPrimes

namespace OMA.Erdos1052Z11NearSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)

set_option maxRecDepth 24000
set_option maxHeartbeats 0

def witnessRows006 : List (ℕ × Bool × ℕ) := [
  (19867, false, 37), (19891, true, 271), (19937, true, 23),
  (19961, true, 157), (20051, true, 7), (20089, true, 5),
  (20113, true, 23), (20123, true, 7), (20129, false, 193),
  (20147, true, 7), (20353, true, 7309), (20393, false, 241),
  (20483, true, 7), (20521, true, 421), (20563, true, 73),
  (20611, false, 67), (20681, false, 241), (20747, false, 5),
  (20753, false, 97), (20809, true, 67), (20849, false, 97),
  (20857, false, 433), (20873, false, 241), (20921, false, 241),
  (20939, true, 7)
]

theorem witnessRows006_checked : witnessRows006.all (fun row =>
    sophieSuccessorRowCheck row.1 row.2.1 row.2.2) = true := by
  apply OMA.Erdos1052Z11NearSophieRowsWithPrimes.near_sophie_rows_checked
  · decide +kernel
  · decide +kernel

end OMA.Erdos1052Z11NearSophieWitnessTable
