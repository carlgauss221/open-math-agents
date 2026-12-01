import Erdos1052Z11NearSophieRowsWithPrimes

namespace OMA.Erdos1052Z11NearSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)

set_option maxRecDepth 24000
set_option maxHeartbeats 0

def witnessRows005 : List (ℕ × Bool × ℕ) := [
  (18521, true, 163), (18587, true, 7), (18593, false, 193),
  (18691, true, 73), (18713, true, 23), (18947, false, 5),
  (18979, true, 73), (19009, true, 2693), (19051, true, 73),
  (19073, true, 223), (19211, true, 7), (19249, true, 5),
  (19259, true, 7), (19403, true, 7), (19457, true, 463),
  (19507, false, 37), (19571, true, 7), (19577, false, 241),
  (19603, true, 487), (19739, true, 7), (19753, true, 67),
  (19763, true, 7), (19777, false, 3457), (19793, false, 97),
  (19819, false, 67)
]

theorem witnessRows005_checked : witnessRows005.all (fun row =>
    sophieSuccessorRowCheck row.1 row.2.1 row.2.2) = true := by
  apply OMA.Erdos1052Z11NearSophieRowsWithPrimes.near_sophie_rows_checked
  · decide +kernel
  · decide +kernel

end OMA.Erdos1052Z11NearSophieWitnessTable
