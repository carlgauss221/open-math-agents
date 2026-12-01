import Erdos1052Z11NearSophieRowsWithPrimes

namespace OMA.Erdos1052Z11NearSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)

set_option maxRecDepth 24000
set_option maxHeartbeats 0

def witnessRows035 : List (ℕ × Bool × ℕ) := [
  (51691, false, 37), (51713, true, 23), (51803, true, 7),
  (51827, true, 7), (51859, false, 47), (51929, true, 223),
  (51977, true, 23), (52027, false, 67), (52057, true, 23),
  (52067, false, 5), (52153, true, 23), (52201, true, 157),
  (52291, false, 67), (52321, true, 23), (52361, false, 241),
  (52363, true, 262657), (52379, true, 7), (52673, true, 23),
  (52721, false, 97), (52747, true, 73), (52769, true, 23),
  (53147, true, 7), (53161, false, 433), (53419, false, 37),
  (53609, false, 241)
]

theorem witnessRows035_checked : witnessRows035.all (fun row =>
    sophieSuccessorRowCheck row.1 row.2.1 row.2.2) = true := by
  apply OMA.Erdos1052Z11NearSophieRowsWithPrimes.near_sophie_rows_checked
  · decide +kernel
  · decide +kernel

end OMA.Erdos1052Z11NearSophieWitnessTable
