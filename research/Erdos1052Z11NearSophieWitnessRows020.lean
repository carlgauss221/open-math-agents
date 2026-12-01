import Erdos1052Z11NearSophieRowsWithPrimes

namespace OMA.Erdos1052Z11NearSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)

set_option maxRecDepth 24000
set_option maxHeartbeats 0

def witnessRows020 : List (ℕ × Bool × ℕ) := [
  (34913, false, 193), (34939, true, 2593), (34961, false, 97),
  (35027, true, 7), (35171, true, 7), (35323, true, 73),
  (35339, true, 7), (35393, true, 587), (35491, false, 37),
  (35507, false, 5), (35521, true, 23), (35531, true, 7),
  (35603, true, 7), (35729, false, 97), (35753, false, 241),
  (35771, true, 7), (35801, true, 199), (35923, false, 37),
  (35963, true, 7), (35969, true, 5), (35993, false, 241),
  (36011, true, 7), (36073, false, 1297), (36097, false, 18433),
  (36137, true, 23)
]

theorem witnessRows020_checked : witnessRows020.all (fun row =>
    sophieSuccessorRowCheck row.1 row.2.1 row.2.2) = true := by
  apply OMA.Erdos1052Z11NearSophieRowsWithPrimes.near_sophie_rows_checked
  · decide +kernel
  · decide +kernel

end OMA.Erdos1052Z11NearSophieWitnessTable
