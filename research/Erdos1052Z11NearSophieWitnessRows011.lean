import Erdos1052Z11NearSophieRowsWithPrimes

namespace OMA.Erdos1052Z11NearSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)

set_option maxRecDepth 24000
set_option maxHeartbeats 0

def witnessRows011 : List (ℕ × Bool × ℕ) := [
  (25873, false, 577), (25913, false, 241), (25939, false, 443),
  (25969, true, 5), (26003, true, 7), (26017, true, 23),
  (26041, false, 433), (26083, true, 487), (26099, true, 7),
  (26107, false, 59), (26113, true, 8353), (26161, false, 577),
  (26177, true, 223), (26203, false, 37), (26209, false, 12097),
  (26267, true, 7), (26297, true, 103), (26387, false, 5),
  (26449, true, 23), (26459, true, 7), (26489, false, 241),
  (26539, true, 73), (26627, true, 7), (26681, false, 241),
  (26801, true, 23)
]

theorem witnessRows011_checked : witnessRows011.all (fun row =>
    sophieSuccessorRowCheck row.1 row.2.1 row.2.2) = true := by
  apply OMA.Erdos1052Z11NearSophieRowsWithPrimes.near_sophie_rows_checked
  · decide +kernel
  · decide +kernel

end OMA.Erdos1052Z11NearSophieWitnessTable
