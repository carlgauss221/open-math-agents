import Erdos1052Z11NearSophieRowsWithPrimes

namespace OMA.Erdos1052Z11NearSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)

set_option maxRecDepth 24000
set_option maxHeartbeats 0

def witnessRows014 : List (ℕ × Bool × ℕ) := [
  (29201, false, 97), (29209, true, 5), (29297, true, 59),
  (29339, true, 7), (29387, true, 7), (29401, false, 433),
  (29411, true, 7), (29587, false, 37), (29633, true, 157),
  (29683, true, 262657), (29753, false, 241), (29833, false, 433),
  (29867, true, 7), (29921, false, 193), (30097, true, 1907),
  (30137, false, 241), (30161, false, 97), (30203, true, 7),
  (30241, true, 23), (30259, false, 71), (30403, false, 797),
  (30467, true, 7), (30497, true, 23), (30593, true, 23),
  (30643, false, 67)
]

theorem witnessRows014_checked : witnessRows014.all (fun row =>
    sophieSuccessorRowCheck row.1 row.2.1 row.2.2) = true := by
  apply OMA.Erdos1052Z11NearSophieRowsWithPrimes.near_sophie_rows_checked
  · decide +kernel
  · decide +kernel

end OMA.Erdos1052Z11NearSophieWitnessTable
