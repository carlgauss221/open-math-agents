import Erdos1052Z11NearSophieRowsWithPrimes

namespace OMA.Erdos1052Z11NearSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)

set_option maxRecDepth 24000
set_option maxHeartbeats 0

def witnessRows022 : List (ℕ × Bool × ℕ) := [
  (37337, false, 241), (37369, true, 23), (37379, true, 7),
  (37483, true, 73), (37489, true, 5), (37507, false, 37),
  (37537, true, 23), (37547, false, 5), (37561, false, 433),
  (37571, true, 7), (37619, true, 7), (37811, true, 7),
  (37889, true, 23), (37907, false, 5), (37987, true, 73),
  (37993, false, 433), (38153, true, 23), (38201, true, 59),
  (38281, false, 433), (38371, false, 37), (38393, false, 241),
  (38449, true, 5), (38611, false, 47), (38651, true, 7),
  (38699, true, 7)
]

theorem witnessRows022_checked : witnessRows022.all (fun row =>
    sophieSuccessorRowCheck row.1 row.2.1 row.2.2) = true := by
  apply OMA.Erdos1052Z11NearSophieRowsWithPrimes.near_sophie_rows_checked
  · decide +kernel
  · decide +kernel

end OMA.Erdos1052Z11NearSophieWitnessTable
