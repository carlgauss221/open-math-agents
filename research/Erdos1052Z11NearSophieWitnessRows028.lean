import Erdos1052Z11NearSophieRowsWithPrimes

namespace OMA.Erdos1052Z11NearSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)

set_option maxRecDepth 24000
set_option maxHeartbeats 0

def witnessRows028 : List (ℕ × Bool × ℕ) := [
  (42281, false, 241), (42283, false, 14221), (42307, false, 5),
  (42323, true, 7), (42331, false, 37), (42337, false, 72577),
  (42379, true, 73), (42403, false, 37), (42443, true, 7),
  (42451, true, 73), (42499, true, 2593), (42571, true, 271),
  (42641, true, 23), (42643, false, 13049), (42649, true, 23),
  (42683, true, 7), (42787, false, 67), (42937, false, 433),
  (42953, false, 241), (43003, true, 262657), (43067, false, 5),
  (43201, true, 421), (43291, true, 271), (43321, false, 433),
  (43331, true, 7)
]

theorem witnessRows028_checked : witnessRows028.all (fun row =>
    sophieSuccessorRowCheck row.1 row.2.1 row.2.2) = true := by
  apply OMA.Erdos1052Z11NearSophieRowsWithPrimes.near_sophie_rows_checked
  · decide +kernel
  · decide +kernel

end OMA.Erdos1052Z11NearSophieWitnessTable
