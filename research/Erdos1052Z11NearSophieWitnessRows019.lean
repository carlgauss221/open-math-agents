import Erdos1052Z11NearSophieRowsWithPrimes

namespace OMA.Erdos1052Z11NearSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)

set_option maxRecDepth 24000
set_option maxHeartbeats 0

def witnessRows019 : List (ℕ × Bool × ℕ) := [
  (33827, true, 7), (33851, true, 7), (33857, true, 623881),
  (33889, true, 5), (33923, true, 7), (33931, true, 271),
  (33937, true, 23), (34019, true, 7), (34123, false, 37),
  (34129, true, 5), (34171, true, 73), (34217, true, 199),
  (34267, false, 37), (34273, true, 67), (34337, false, 193),
  (34361, false, 241), (34649, true, 5), (34651, true, 271),
  (34667, true, 7), (34721, true, 23), (34739, true, 7),
  (34763, true, 7), (34819, true, 73), (34841, false, 241),
  (34883, true, 7)
]

theorem witnessRows019_checked : witnessRows019.all (fun row =>
    sophieSuccessorRowCheck row.1 row.2.1 row.2.2) = true := by
  apply OMA.Erdos1052Z11NearSophieRowsWithPrimes.near_sophie_rows_checked
  · decide +kernel
  · decide +kernel

end OMA.Erdos1052Z11NearSophieWitnessTable
