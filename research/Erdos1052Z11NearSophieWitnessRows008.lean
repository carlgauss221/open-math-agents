import Erdos1052Z11NearSophieRowsWithPrimes

namespace OMA.Erdos1052Z11NearSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)

set_option maxRecDepth 24000
set_option maxHeartbeats 0

def witnessRows008 : List (ℕ × Bool × ℕ) := [
  (21937, true, 157), (21977, false, 241), (22003, true, 73),
  (22091, true, 7), (22153, false, 433), (22273, true, 311),
  (22283, true, 7), (22291, true, 73), (22409, true, 23),
  (22441, false, 433), (22481, false, 97), (22483, false, 59),
  (22531, false, 37), (22571, true, 7), (22643, true, 7),
  (22691, true, 7), (22739, true, 7), (22769, false, 97),
  (22811, true, 7), (22817, false, 193), (22859, true, 7),
  (22961, false, 97), (23027, true, 7), (23081, true, 157),
  (23099, true, 7)
]

theorem witnessRows008_checked : witnessRows008.all (fun row =>
    sophieSuccessorRowCheck row.1 row.2.1 row.2.2) = true := by
  apply OMA.Erdos1052Z11NearSophieRowsWithPrimes.near_sophie_rows_checked
  · decide +kernel
  · decide +kernel

end OMA.Erdos1052Z11NearSophieWitnessTable
