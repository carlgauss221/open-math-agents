import Erdos1052Z11NearSophieRowsWithPrimes

namespace OMA.Erdos1052Z11NearSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)

set_option maxRecDepth 24000
set_option maxHeartbeats 0

def witnessRows026 : List (ℕ × Bool × ℕ) := [
  (39883, false, 37), (39929, true, 157), (39979, true, 262657),
  (40129, true, 379), (40241, false, 97), (40283, true, 7),
  (40289, true, 59), (40387, false, 37), (40427, false, 5),
  (40433, true, 59), (40507, true, 73), (40531, false, 37),
  (40577, true, 103), (40609, true, 67), (40763, true, 7),
  (40771, true, 2593), (40819, false, 37), (40883, true, 7),
  (40961, true, 1637), (41011, true, 73), (41017, true, 269),
  (41057, true, 23), (41131, true, 271), (41179, false, 37),
  (41233, true, 23)
]

theorem witnessRows026_checked : witnessRows026.all (fun row =>
    sophieSuccessorRowCheck row.1 row.2.1 row.2.2) = true := by
  apply OMA.Erdos1052Z11NearSophieRowsWithPrimes.near_sophie_rows_checked
  · decide +kernel
  · decide +kernel

end OMA.Erdos1052Z11NearSophieWitnessTable
